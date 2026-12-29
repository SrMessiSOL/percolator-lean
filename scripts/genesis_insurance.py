"""Signed LiteSVM helpers for Genesis deposits into Toly's two reserve pools.

The Core and Insurance programs are the exact ELFs from programs.json. The
market parameters and optional withdrawal delays below are test inputs.
"""
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack_from

from solders.instruction import Instruction
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM
from solders.token import ID as TOKEN
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

if __package__:
    from . import test_futarchy as gov
    from .test_futarchy_claims import meta
else:
    import test_futarchy as gov
    from test_futarchy_claims import meta


@dataclass(frozen=True)
class Position:
    book: Pubkey
    ballot: Pubkey
    owner: Pubkey
    pool: Pubkey
    receipt: Pubkey
    source: Pubkey
    temporary: Pubkey


@dataclass
class Bank:
    ins: Pubkey
    core: Pubkey
    insurance: Pubkey
    buffer: Pubkey
    dex: Pubkey
    market: Pubkey
    vault: Pubkey
    quote: Pubkey
    positions: dict[tuple[Pubkey, int], Position] = field(default_factory=dict)


def word(t, account, offset):
    return unpack_from("<Q", t.data(account), offset)[0]


def setup(t, build, *, cooldown=0, delay=0, trade_fee_bps=0, recipient=None):
    """Initialize one real DEX, market, insurance pool and buffer pool."""
    ins, core = Pubkey.new_unique(), Pubkey.new_unique()
    manifest = json.loads((gov.ROOT / "programs.json").read_text(encoding="utf-8"))
    for program, filename in ((ins, "insurance_module.so"), (core, "percolator.so")):
        expected = next(row for row in manifest if row["file"] == filename)
        binary = (Path(build) / filename).read_bytes()
        t.assertEqual(len(binary), expected["size"], filename)
        t.assertEqual(sha256(binary).hexdigest(), expected["sha256"], filename)
        t.vm.add_program(program, binary)

    return create_pools(t, ins, core, cooldown=cooldown, delay=delay,
                        trade_fee_bps=trade_fee_bps, recipient=recipient)


def create_pools(t, ins, core, *, cooldown=0, delay=0, trade_fee_bps=0, recipient=None):
    """Create another market under the same loaded program identities."""
    quote = t.mints[1]
    dex = t.create(80, core)
    vault = Pubkey.find_program_address([b"dvlt", bytes(dex)], core)[0]
    t.send(Instruction(core, bytes(2), [
        meta(dex, "sw"), meta(t.payer, "sw"), meta(quote), meta(vault, "w"), meta(TOKEN), meta(SYSTEM)]))
    t.assertEqual(t.data(dex)[:4], b"PDEX")
    t.assertEqual(t.data(dex)[8:72], bytes(quote) + bytes(vault))
    t.assertEqual(t.data(vault)[:72], bytes(quote) + bytes(vault) + bytes(8))

    market = t.create(456, core)
    seeds = [bytes(market), pack("<Q", cooldown), pack("<Q", delay)]
    insurance, buffer = [Pubkey.find_program_address([tag, *seeds], ins)[0] for tag in (b"insp", b"bufp")]
    recipient = t.payer if recipient is None else recipient
    terms = pack("<B10Q", 2, 1000, 500, 50, trade_fee_bps, 75, 10**12, 50, 1, 0, 10_000)
    terms += bytes(recipient) + bytes(insurance) + bytes(buffer) + bytes(t.payer)
    t.send(Instruction(core, terms, [meta(dex, "w"), meta(market, "sw"), meta(quote), meta(t.payer)]))
    t.assertEqual(t.data(market)[:5], b"MKTP\0")
    t.assertEqual(t.data(market)[16:48], bytes(dex))
    t.assertEqual(t.data(market)[80:112], bytes(recipient))
    t.assertEqual(word(t, market, 232), trade_fee_bps)
    t.assertEqual(t.data(market)[112:176], bytes(insurance) + bytes(buffer))
    t.assertEqual((word(t, market, 8), word(t, dex, 72)), (1, 2))

    for kind, pool in enumerate((insurance, buffer)):
        t.send(Instruction(ins, pack("<BQQ", 7 * kind, cooldown, delay), [
            meta(pool, "w"), meta(t.payer, "sw"), meta(market), meta(dex), meta(quote), meta(core), meta(SYSTEM)]))
        t.assertEqual(t.vm.get_account(pool).owner, ins)
        p = t.data(pool)
        t.assertEqual((p[:4], p[5]), (b"INSP", kind))
        t.assertEqual(p[8:], pack("<QQ", cooldown, 0) + bytes(core) + bytes(dex)
                      + bytes(market) + bytes(quote) + pack("<QQ", delay, 1))
    return Bank(ins, core, insurance, buffer, dex, market, vault, quote)


def deposit_ix(t, bank, owner, kind, amount, book, ballot, *, min_shares=1):
    """Prepare wallets and an unused receipt if needed. Only Genesis can sign for the ballot."""
    t.assertIn(kind, (0, 1))
    pool = (bank.insurance, bank.buffer)[kind]
    key = ballot, kind
    if key not in bank.positions:
        bank.positions[key] = Position(book, ballot, owner, pool, t.create(128, bank.ins),
                                       t.wallet(bank.quote, owner), t.wallet(bank.quote, ballot))
    p = bank.positions[key]
    t.assertEqual((p.book, p.owner), (book, owner))
    shortfall = amount - t.balance(p.source)
    if shortfall > 0:
        t.send(Instruction(TOKEN, pack("<BQ", 7, shortfall),
                           [meta(bank.quote, "w"), meta(p.source, "w"), meta(t.dao, "s")]))
    fresh = t.data(p.receipt)[:4] == bytes(4)
    return Instruction(gov.PROGRAM, pack("<BQQ", 27, amount, min_shares), [
        meta(book, "w"), meta(ballot, "w"), meta(owner, "s"), meta(pool, "w"),
        meta(p.receipt, "sw" if fresh else "w"), meta(bank.dex, "w"), meta(bank.market, "w"),
        meta(p.source, "w"), meta(p.temporary, "w"), meta(bank.quote), meta(bank.vault, "w"),
        meta(TOKEN), meta(bank.core), meta(bank.ins)])


def deposit(t, bank, owner, kind, amount, book, ballot, *, min_shares=1):
    """Assert actual Core cash, vault, share and receipt deltas for an unimpaired market."""
    ix = deposit_ix(t, bank, owner, kind, amount, book, ballot, min_shares=min_shares)
    p = bank.positions[ballot, kind]
    cash = (368, 392)[kind]
    total, nav = word(t, p.pool, 16), word(t, bank.market, cash)
    issued = amount - 1_000 if total == 0 else amount * total // nav
    prior = word(t, p.receipt, 8)
    vault, source, temp = (t.balance(key) for key in (bank.vault, p.source, p.temporary))
    t.send(ix)
    t.assertEqual(t.data(p.receipt)[:4], b"INSR")
    t.assertEqual(t.data(p.receipt)[16:80], bytes(p.pool) + bytes(ballot))
    t.assertEqual(word(t, p.receipt, 8), prior + issued)
    t.assertEqual(word(t, p.pool, 16), total + issued if total else nav + amount)
    t.assertEqual(word(t, bank.market, cash), nav + amount)
    t.assertEqual((t.balance(bank.vault), t.balance(p.source), t.balance(p.temporary)),
                  (vault + amount, source - amount, temp))
    return p


def exit_ix(bank, p, op=37, minimum=1):
    """Request (36), collect (37), forfeit a wiped-out receipt (38), or cancel a request (39)."""
    if op not in (36, 37, 38, 39):
        raise ValueError("Unknown receipt operation")
    write = "w" if op in (37, 38) else ""
    accounts = [meta(p.book, write), meta(p.ballot, write), meta(p.owner, "s"), meta(p.pool, write),
                meta(p.receipt, "w")]
    if op == 37:
        return Instruction(gov.PROGRAM, pack("<BQ", op, minimum), accounts + [
            meta(bank.dex), meta(bank.market, "w"), meta(p.source, "w"), meta(bank.quote),
            meta(bank.vault, "w"), meta(TOKEN), meta(bank.core), meta(bank.ins)])
    return Instruction(gov.PROGRAM, bytes([op]), accounts + [meta(bank.market), meta(bank.ins)])


def exit(t, bank, p, op=37, minimum=1):
    shares = word(t, p.receipt, 8)
    source, vault = t.balance(p.source), t.balance(bank.vault)
    t.send(exit_ix(bank, p, op, minimum))
    paid = t.balance(p.source) - source
    t.assertEqual(t.balance(bank.vault), vault - paid)
    t.assertEqual(word(t, p.receipt, 8), 0 if op in (37, 38) else shares)
    t.assertEqual(word(t, p.receipt, 88), shares if op == 36 else 0)
    if op == 37:
        t.assertGreaterEqual(paid, minimum)
    else:
        t.assertEqual(paid, 0)
    return paid


def _fund_traders(t, bank, collateral):
    owners = t.key(), t.key()
    portfolios = []
    for owner in owners:
        portfolio = t.create(136 + 8 * 96, bank.core)
        portfolios.append(portfolio)
        wallet = t.wallet(bank.quote, owner, collateral)
        t.send(Instruction(bank.core, bytes([5]), [
            meta(bank.dex), meta(portfolio, "sw"), meta(owner, "s")]))
        t.send(Instruction(bank.core, pack("<BQ", 6, collateral), [
            meta(bank.dex), meta(portfolio, "w"), meta(owner, "s"), meta(wallet, "w"),
            meta(bank.quote), meta(bank.vault, "w"), meta(TOKEN)]))
        t.assertEqual(t.balance(wallet), 0)
        t.assertEqual(word(t, portfolio, 104), collateral)
    return owners, portfolios


def _mark(t, bank, price):
    t.vm.warp_to_slot(t.vm.get_clock().slot + 2)
    t.send(Instruction(bank.core, pack("<BQ", 4, price), [meta(bank.market, "w"), meta(t.payer, "s")]))
    t.assertEqual(word(t, bank.market, 280), price)


def _trade(t, bank, owners, portfolios, quantity):
    t.send(Instruction(bank.core, pack("<BBBQQ", 11, 0, 0, quantity, 0), [
        meta(bank.dex), *(meta(p, "w") for p in portfolios),
        *(meta(k, "s") for k in owners), meta(bank.market, "w")]))


def trade_round_trip(t, bank, quantity=501_000_000):
    """Accrue real Core fees without claiming them or drawing on either reserve."""
    m = bank.market
    t.assertEqual(word(t, m, 352), 0)
    before, cash = word(t, m, 400), t.balance(bank.vault)
    reserves = t.data(m)[360:400], t.data(bank.insurance), t.data(bank.buffer)
    # At a 1:1 mark the notional in quote atoms equals quantity. Fees round
    # up per opening trader. Closing the same position carries no extra fee.
    fee = (quantity * word(t, m, 232) + 9_999) // 10_000
    collateral = max(100_000_000, (quantity + 3) // 4)
    owners, portfolios = _fund_traders(t, bank, collateral)
    _mark(t, bank, 1_000_000)
    _trade(t, bank, owners, portfolios, quantity)
    t.assertEqual(word(t, m, 352), 2)
    t.assertEqual(word(t, m, 400), before + 2 * fee)
    _trade(t, bank, owners[::-1], portfolios[::-1], quantity)
    t.assertEqual((word(t, m, 320), word(t, m, 328), word(t, m, 352)), (0, 0, 0))
    accrued = word(t, m, 400) - before
    t.assertEqual(accrued, 2 * fee)
    for portfolio in portfolios:
        t.assertEqual(unpack_from("<4Q", t.data(portfolio), 104), (collateral - fee, 0, 0, 0))
    remaining = sum(word(t, portfolio, 104) for portfolio in portfolios)
    t.assertEqual(t.balance(bank.vault) - cash, remaining + accrued)
    t.assertEqual((t.data(m)[360:400], t.data(bank.insurance), t.data(bank.buffer)), reserves)
    return accrued


def close_resolved(t, bank):
    """Try Core op 26. Check the rent refund or the exact nonzero-state error."""
    m = bank.market
    account = t.vm.get_account(m)
    t.assertEqual(account.data[4], 2)
    rent_to = Pubkey.from_bytes(account.data[176:208])
    before = t.vm.get_balance(rent_to) or 0
    # Active legs, realized pool, insurance, positive PnL, buffer and accrued rewards.
    held = any(word(t, m, off) for off in (352, 360, 368, 376, 392, 400))
    close = Instruction(bank.core, bytes([26]), [meta(m, "w"), meta(rent_to, "w")])
    t.vm.expire_blockhash()
    tx = Transaction.new_signed_with_payer([close], t.payer, [t.keys[t.payer]], t.vm.latest_blockhash())
    result = t.vm.send_transaction(tx)
    if held:
        t.assertIsInstance(result, FailedTransactionMetadata)
        t.assertEqual(result.err(), TransactionErrorInstructionError(0, InstructionErrorCustom(119)))
        t.assertEqual(t.vm.get_account(m), account)
        fee = result.meta().fee()
    else:
        t.assertIsInstance(result, TransactionMetadata)
        t.assertIsNone(t.vm.get_account(m))
        fee = result.fee()
    refund = 0 if held else account.lamports
    t.assertEqual(t.vm.get_balance(rent_to) or 0, before + refund - (fee if rent_to == t.payer else 0))
    return not held


def resolve_and_close(t, bank, collect, *, on_wind_down=None):
    """Resolve a flat market, claim its fees and check whether Core can close it."""
    m = bank.market
    fees = word(t, m, 400)
    t.assertGreater(fees, 0)
    t.assertEqual(unpack_from("<6Q", t.data(m), 320), (0,) * 6)
    t.assertEqual(word(t, m, 376), 0)
    recipient = t.data(m)[80:112]
    stale = word(t, m, 288) + word(t, m, 264) + 1
    if t.vm.get_clock().slot < stale:
        t.vm.warp_to_slot(stale)
    for op, status in ((14, 1), (16, 2)):
        t.send(Instruction(bank.core, bytes([op]), [meta(m, "w")]))
        t.assertEqual(t.data(m)[4], status)
        t.assertEqual(t.data(m)[80:112], recipient)
        t.assertEqual(word(t, m, 400), fees)
        if status == 1 and on_wind_down is not None:
            on_wind_down()

    resolved, balance = t.data(m), t.balance(bank.vault)
    t.assertFalse(close_resolved(t, bank))
    collect()
    t.assertEqual(t.data(m), resolved[:400] + bytes(8) + resolved[408:])
    t.assertEqual(t.balance(bank.vault), balance - fees)
    # In this unimpaired fixture, withdrawing every receipt leaves only the
    # first deposit's DEAD_INS_SHARES. A never-funded pool has none.
    for pool, off in ((bank.insurance, 368), (bank.buffer, 392)):
        shares = word(t, pool, 16)
        t.assertIn(shares, (0, 1_000))
        t.assertEqual(word(t, m, off), shares)
    return close_resolved(t, bank)


def liquidate_short(t, bank, loss):
    """Real Core trade and liquidation. No changes to account data outside the programs.

    The two new portfolios post 100,000 atoms each for one contract at
    1,000,000. The short covers its full collateral, then the buffer pays
    the rest. As in svm-runner/src/world.rs, postpone keeper settlement
    while moving the oracle within its price limit every two slots.
    """
    t.assertIn(loss, (50_000, 100_000))
    m = bank.market
    t.assertEqual(word(t, m, 392), 100_000)
    cash, insured = t.balance(bank.vault), word(t, m, 368)
    owners, (long, short) = _fund_traders(t, bank, 100_000)
    _mark(t, bank, 1_000_000)
    _trade(t, bank, owners, (long, short), 1_000_000)
    t.assertEqual(word(t, m, 352), 2)
    for price in range(1_005_000, 1_100_000 + loss + 1, 5_000):
        _mark(t, bank, price)
    t.send(Instruction(bank.core, bytes([12]), [meta(bank.dex), meta(short, "w"), meta(m, "w")]))
    t.assertEqual(word(t, m, 352), 1)
    t.assertEqual((word(t, short, 104), word(t, short, 112)), (0, 0))
    t.assertEqual(word(t, m, 360), 100_000 + loss)
    t.assertEqual(word(t, m, 392), 100_000 - loss)
    if loss < 100_000:
        t.send(Instruction(bank.core, bytes([10]), [meta(bank.dex), meta(long, "w"), meta(m, "w")]))
        t.assertEqual(word(t, long, 104) + word(t, long, 112), 200_000 + loss)
    t.assertEqual(word(t, m, 368), insured)
    t.assertEqual(t.balance(bank.vault), cash + 200_000)
