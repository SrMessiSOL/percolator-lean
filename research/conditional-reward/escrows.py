"""Executable traces for pre-funded vetoes. No RPC, wallet, or program calls."""
from dataclasses import dataclass
from collections import Counter
from auction import Receipt, escrow, require, settle_low_trial


@dataclass(frozen=True)
class Clock:
    genesis: int
    epoch: int
    delay: int
    vote: int

    def __post_init__(self):
        require(self.genesis >= 0 and min(self.epoch, self.delay, self.vote) > 0,
                "invalid clock")

    def safe(self):
        return self.vote + self.epoch <= (self.delay - 1) * self.epoch

    def apply_deadline(self, end):
        return end + (self.delay + 2) * self.epoch

    def activation(self, slot):
        require(slot >= self.genesis, "not live")
        now = (slot - self.genesis) // self.epoch
        return self.genesis + (now + self.delay) * self.epoch


class Session:
    """Open immutable paired batches. One receipt covers all submitted traders."""
    def __init__(self, key, trial, start, end, budget):
        require(start < end and end - start == sum(r.slots for r in trial.schedule),
                "incomplete observation schedule")
        require(sum(r.pot for r in trial.schedule) <= budget, "overcommitted")
        self.key, self.trial, self.start, self.end = key, trial, start, end
        self.books, self.budget, self.result = (), budget, None
        self.cash, self.stock = Counter(), Counter()

    def record(self, key, index, slot, pair, cash, stock):
        require(key == self.key and index == len(self.books) < len(self.trial.schedule),
                "wrong round or proposal")
        left = self.start + sum(r.slots for r in self.trial.schedule[:index])
        require(self.result is None and left <= slot < left + self.trial.schedule[index].slots,
                "outside recording window")
        updated = self.books + (tuple(tuple(book) for book in pair),)
        needed_cash, needed_stock, _ = escrow(self.trial, updated)
        require(needed_cash <= cash and needed_stock <= stock, "missing collateral")
        self.books, self.cash, self.stock = updated, needed_cash, needed_stock

    def _settle(self, slot, *, original, ceiling_case):
        require(self.result is None and slot >= self.end, "early or already settled")
        self.result = settle_low_trial(self.trial, self.books, self.cash, self.stock, self.budget,
                                      original=original, ceiling_case=ceiling_case)
        return self.result

    def _refund(self, slot):
        require(self.result is None and slot >= self.end, "early or already settled")
        self.result = Receipt("VOID", self.cash.copy(), self.stock.copy(), Counter(), 0, 0, self.budget)
        return self.result


class Hold:
    """Accounting for one decision + one veto. Funds are already net of all debts."""
    def __init__(self, key, clock, start, free, proposal, veto, proposal_trial, veto_trial, *,
                 ceiling_case):
        require(ceiling_case in ("strict", "match-ceiling"), "choose a ceiling experiment")
        require(proposal_trial.ticks == veto_trial.ticks, "different price grid")
        self._ceiling_case = ceiling_case
        self._approval = None
        require(start >= clock.genesis and clock.safe(), "unsafe activation window")
        require(min(proposal, veto) > 0 and proposal + veto <= free, "both pots required")
        for trial, budget in [(proposal_trial, proposal), (veto_trial, veto)]:
            require(trial.rate > 0 and trial.rounding == "up", "expected positive fee rounded up")
            require(sum(r.slots for r in trial.schedule) == clock.vote, "wrong voting period")
            require(sum(r.pot for r in trial.schedule) <= budget, "underfunded schedule")
        self.proposal_trial, self.veto_trial = proposal_trial, veto_trial
        self.key, self.clock, self.end = key, clock, start + clock.vote
        self.free, self.proposal, self.veto = free - proposal - veto, proposal, veto
        self.proposal_session = Session(key, proposal_trial, start, self.end, proposal)
        self.deadline = clock.apply_deadline(self.end)
        self.approved = self.revoked = self.expired = False
        self.activate = self.session = self.veto_outcome = self._veto_start = None
        self.last = start

    def finish(self, slot, decision):
        require(self.proposal and decision is self.proposal_session and decision.key == self.key and self.last <= slot and
                decision.end == self.end and decision.start == self.end - self.clock.vote and
                decision.trial == self.proposal_trial and decision.budget == self.proposal and
                slot >= self.end, "wrong settlement")
        if slot >= self.deadline:
            result = decision._refund(slot)
        else:
            result = decision._settle(slot, original=None, ceiling_case=self._ceiling_case)
        self.approved = result.outcome == "PASS"
        if self.approved:
            self._approval = result.evidence
        # Fees are segregated for future Reward cycles, never credited to either cap.
        self.free += decision.result.carry
        self.proposal, self.last = 0, slot
        if not self.approved:
            self.free += self.veto
            self.veto, self.expired = 0, True

    @property
    def approval(self):
        return self._approval

    def schedule(self, key, slot):
        require(key == self.key and self.last <= slot < self.deadline and
                self.approved and not self.revoked and self.activate is None, "cannot apply")
        self.activate = self.clock.activation(slot)
        self.deadline = self.activate
        self.last = slot

    def start_veto(self, key, slot):
        require(key == self.key and self.last <= slot and self.approved and
                self.session is None and slot + self.clock.vote < self.deadline,
                "wrong target or too late")
        self.session = Session(("veto", self.key), self.veto_trial, slot,
                               slot + self.clock.vote, self.veto)
        self._veto_start = self.last = slot
        return self.session

    def _check_veto(self):
        s = self.session
        require(self.approval is not None and s is not None and s.key == ("veto", self.key)
                and s.trial == self.veto_trial and s.budget == self.veto and s.result is None
                and s.start == self._veto_start and s.end == self._veto_start + self.clock.vote,
                "veto terms changed")

    def finish_veto(self, slot, key):
        require(self.session is not None and self.veto_outcome is None and key == self.key
                and self.last <= slot < self.deadline, "wrong veto or too late")
        self._check_veto()
        result = self.session._settle(slot, original=self.approval, ceiling_case=self._ceiling_case)
        self.veto_outcome = result.outcome
        self.revoked = result.outcome == "PASS"
        self.veto, self.last = result.carry, slot
        return result

    def expire(self, slot):
        require(self.last <= slot and self.deadline <= slot and not self.expired, "not due")
        if self.proposal:
            self.finish(slot, self.proposal_session)
            return
        if self.session is not None and self.veto_outcome is None:
            self._check_veto()
            self.session._refund(slot)
            self.veto_outcome = "LATE"
        self.free += self.veto
        self.veto, self.last, self.expired = 0, slot, True
