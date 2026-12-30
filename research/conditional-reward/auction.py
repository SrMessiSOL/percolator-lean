"""Exact, offline experiments. All monetary inputs are integer atoms or lots."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Order:
    owner: str
    buy: bool
    limit: int
    lots: int

    def __post_init__(self):
        require(self.owner and self.limit > 0 and self.lots > 0, "bad order")

    def accepts(self, price):
        return self.limit >= price if self.buy else self.limit <= price


@dataclass(frozen=True)
class Batch:
    slots: int
    pot: int
    virtual: int

    def __post_init__(self):
        require(self.slots > 0 and self.pot >= 0 and self.virtual >= 0, "bad batch")


@dataclass(frozen=True)
class Trial:
    ticks: tuple[int, ...]
    schedule: tuple[Batch, ...]
    minimum: int
    rate: Fraction
    scale: int
    rounding: str

    def __post_init__(self):
        object.__setattr__(self, "ticks", tuple(self.ticks))
        object.__setattr__(self, "schedule", tuple(self.schedule))
        require(all(isinstance(b, Batch) for b in self.schedule), "invalid batch schedule")
        require(self.ticks and self.ticks[0] > 0 and tuple(sorted(set(self.ticks))) == self.ticks,
                "grid must be positive, sorted and unique")
        require(self.schedule and self.minimum > 0, "empty coverage or depth")
        require(isinstance(self.rate, Fraction) and self.rate >= 0, "expected exact fee rate")
        require(self.ticks[-1] < 2**64 and sum(b.slots for b in self.schedule) < 2**64,
                "price or duration exceeds u64")
        require(self.scale > 0, "missing display precision")
        require(self.rounding in ("up", "down"), "choose a rounding experiment")

    def charge(self, price, lots):
        n = self.rate * price * lots
        if self.rounding == "down":
            return n.numerator // n.denominator
        return -(-n.numerator // n.denominator)


def native(pot, virtual, tenders):
    """Compare gross liability, individual payouts, rounding residue and carry."""
    total = sum(tenders)
    den = total + virtual
    gross = pot * total // den if total else 0
    payouts = [pot * x // den if total else 0 for x in tenders]
    return gross, payouts, gross - sum(payouts), pot - gross


def profile(ticks, book):
    def depth(price, buy):
        return sum(o.lots for o in book if o.buy == buy and o.accepts(price))
    return {p: min(depth(p, True), depth(p, False)) for p in ticks}


def peaks(scores, minimum):
    best = max(scores.values())
    return [p for p, v in scores.items() if v == best and v >= minimum]


def envelope(scores, k, minimum):
    """Worst prices after deletions. 'stable' also preserves uniqueness."""
    require(k >= 0, "negative perturbation")
    floor = max(scores.values()) - k
    if floor < minimum:
        return None
    prices = [p for p, v in scores.items() if v >= floor]
    return min(prices), max(prices), len(prices) == 1


def bounds(trial, books, k):
    """Returns bounds on PASS minus FAIL and a sufficient uniqueness flag."""
    if len(books) != len(trial.schedule):
        return None
    low = high = 0
    stable = True
    for r, pair in zip(trial.schedule, books):
        yes, no = (envelope(profile(trial.ticks, b), k, trial.minimum) for b in pair)
        if not yes or not no:
            return None
        low += (yes[0] - no[1]) * r.slots
        high += (yes[1] - no[0]) * r.slots
        stable &= yes[2] and no[2]
    return low, high, stable


@dataclass
class Plan:
    price: int
    crossed: int
    burned: int
    buys: Counter
    sells: Counter
    fees: Counter

    @property
    def spent(self):
        return self.price * self.burned


def quote(trial, r, book):
    """Reproduce the initial unique-only control experiment."""
    return peer_plan(trial, r, book, priority="unique")


def peer_plan(trial, r, book, *, priority):
    scores = profile(trial.ticks, book)
    best = peaks(scores, trial.minimum)
    require(priority in ("unique", "low", "high"), "unknown tick priority")
    if not best or (priority == "unique" and len(best) != 1):
        return None
    price = best[-1] if priority == "high" else best[0]
    crossed = scores[price]
    eligible = [o for o in book if o.accepts(price)]
    bids = sorted([o for o in eligible if o.buy], key=lambda o: -o.limit)
    asks = sorted([o for o in eligible if not o.buy], key=lambda o: o.limit)
    # Only leftover supply can go to Reward. It never influences the reference.
    residual = sum(o.lots for o in asks) - crossed
    burn = min(residual, max(0, r.pot // price - r.virtual))
    plan = Plan(price, crossed, burn, Counter(), Counter(), Counter())
    for queue, fills in [(bids, plan.buys), (asks, plan.sells)]:
        peers = crossed
        protocol = burn if queue is asks else 0
        for o in queue:
            traded = min(peers, o.lots)
            peers -= traded
            extra = min(protocol, o.lots - traded)
            protocol -= extra
            fills[o.owner] += traded + extra
            plan.fees[o.owner] += trial.charge(price, o.lots)
        require(peers == protocol == 0, "incomplete matching")
    require(plan.spent <= r.pot, "unfunded purchase")
    return plan


def escrow(trial, books):
    """Reuse principal between mutually exclusive worlds only, never fees."""
    cash, stock, fees = [Counter(), Counter()], [Counter(), Counter()], Counter()
    for pair in books:
        require(len(pair) == 2, "expected a book pair")
        for world, book in enumerate(pair):
            buyers = {o.owner for o in book if o.buy}
            sellers = {o.owner for o in book if not o.buy}
            require(not buyers & sellers, "same owner on both sides")
            for o in book:
                require(o.limit in trial.ticks, "limit outside fixed grid")
                if o.buy:
                    cash[world][o.owner] += o.limit * o.lots
                else:
                    stock[world][o.owner] += o.lots
                worst = o.limit if o.buy else trial.ticks[-1]
                fees[o.owner] += trial.charge(worst, o.lots)
    return (cash[0] | cash[1]) + fees, stock[0] | stock[1], fees


def compared(trial, books):
    """Both treatments of ties. A range diagnosis never selects fills."""
    if len(books) != len(trial.schedule):
        return "VOID", "VOID"
    lows, highs = [0, 0], [0, 0]
    unique = True
    for batch, pair in zip(trial.schedule, books):
        require(len(pair) == 2, "expected a book pair")
        for w, book in enumerate(pair):
            prices = peaks(profile(trial.ticks, book), trial.minimum)
            if not prices:
                return "VOID", "VOID"
            unique &= len(prices) == 1
            lows[w] += min(prices) * batch.slots
            highs[w] += max(prices) * batch.slots
    total = sum(r.slots for r in trial.schedule)

    def avg(n):
        return n * trial.scale // total

    if avg(lows[0]) > avg(highs[1]):
        result = "PASS"
    elif avg(highs[0]) <= avg(lows[1]):
        result = "FAIL"
    else:
        result = "INDETERMINATE"
    return result if unique else "VOID", result


@dataclass(frozen=True)
class Evidence:
    """Exact slot-weighted sums for both branches of a single decision."""
    yes: int
    no: int
    ticks: tuple[int, ...]
    slots: int

    def __post_init__(self):
        require(0 < self.slots < 2**64 and self.ticks and
                0 < self.ticks[0] <= self.ticks[-1] < 2**64, "bad price domain")
        require(self.ticks[0] * self.slots <= min(self.yes, self.no) and
                max(self.yes, self.no) <= self.ticks[-1] * self.slots, "invalid paired sums")

    def display(self, scale):
        require(scale > 0, "nonpositive display scale")
        return self.yes * scale // self.slots, self.no * scale // self.slots

    def at_ceiling(self):
        return self.yes == self.ticks[-1] * self.slots and self.no == self.ticks[0] * self.slots


def improvement(original, veto, *, ceiling_case):
    """Require the precise prior PASS pair. No division of price ratios."""
    require(ceiling_case in ("strict", "match-ceiling"), "explicit ceiling experiment required")
    require(original.yes > original.no, "no original approval")
    require(original.ticks == veto.ticks, "different price grid")
    if veto.yes <= veto.no:
        return False
    if veto.yes * original.no > original.yes * veto.no:
        return True
    return ceiling_case == "match-ceiling" and original.at_ceiling() and veto.at_ceiling()


def observed(trial, plans):
    total = sum(batch.slots for batch in trial.schedule)

    def numerator(i):
        return sum(r.slots * pair[i].price for r, pair in zip(trial.schedule, plans, strict=True))

    return Evidence(numerator(0), numerator(1), trial.ticks, total)


@dataclass(frozen=True)
class Receipt:
    outcome: str
    returned_quote: Counter
    returned_coin: Counter
    fees_future: Counter
    spent: int
    burned: int
    carry: int
    evidence: Evidence | None = None


def settle_unique_trial(trial, books, available_quote, available_coin, funded):
    """Earlier control, kept for counterfactual comparisons only."""
    return _settle(trial, books, available_quote, available_coin, funded,
                   priority="unique", original=None, ceiling_case=None)


def settle_low_trial(trial, books, available_quote, available_coin, funded, *,
                     original, ceiling_case):
    """Research B. PASS on a veto means revoke. FAIL means keep and settle KEEP."""
    require(ceiling_case in ("strict", "match-ceiling"), "explicit ceiling experiment required")
    require(trial.rounding == "up" and trial.rate > 0, "positive rounded-up charge required")
    return _settle(trial, books, available_quote, available_coin, funded,
                   priority="low", original=original, ceiling_case=ceiling_case)


def _settle(trial, books, available_quote, available_coin, funded, *,
            priority, original, ceiling_case):
    cap = sum(batch.pot for batch in trial.schedule)
    require(funded >= cap, "proposal budget not locked")
    cash, stock, fee_hold = escrow(trial, books)
    require(cash <= available_quote and stock <= available_coin, "missing collateral")
    plans = []
    if len(books) == len(trial.schedule):
        for batch, pair in zip(trial.schedule, books):
            sides = tuple(peer_plan(trial, batch, book, priority=priority) for book in pair)
            if None in sides:
                break
            plans.append(sides)
    if len(plans) != len(trial.schedule):
        return Receipt("VOID", cash, stock, Counter(), 0, 0, funded)
    prices = observed(trial, plans)
    if priority == "unique":
        # Historical control reproduces the earlier truncated comparison only.
        yes, no = prices.display(trial.scale)
        won = yes > no
    elif original is None:
        won = prices.yes > prices.no
    else:
        won = improvement(original, prices, ceiling_case=ceiling_case)
    outcome = "PASS" if won else "FAIL"
    quote_out, coin_out = cash.copy(), stock.copy()
    fees, spent, burned = Counter(), 0, 0
    for pair in plans:
        for plan in pair:
            fees.update(plan.fees)
        chosen = pair[int(not won)]
        spent += chosen.spent
        burned += chosen.burned
        for owner, lots in chosen.buys.items():
            quote_out[owner] -= lots * chosen.price
            coin_out[owner] += lots
        for owner, lots in chosen.sells.items():
            coin_out[owner] -= lots
            quote_out[owner] += lots * chosen.price
    require(fees <= fee_hold, "underfunded fees")
    quote_out.subtract(fees)
    require(quote_out >= Counter() and coin_out >= Counter(), "negative credit")
    require(quote_out.total() + fees.total() == cash.total() + spent, "quote mismatch")
    require(coin_out.total() + burned == stock.total(), "coin mismatch")
    require(spent <= cap, "cross-round overspend")
    return Receipt(outcome, quote_out, coin_out, fees, spent, burned, funded - spent, prices)
