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


def setup(t, build, *, cooldown=0, delay=0):
    """Initialize one real DEX, market, insurance pool and buffer pool."""
    ins, core = Pubkey.new_unique(), Pubkey.new_unique()
    manifest = json.loads((gov.ROOT / "programs.json").read_text(encoding="utf-8"))
    for program, filename in ((ins, "insurance_module.so"), (core, "percolator.so")):
        expected = next(row for row in manifest if row["file"] == filename)
        binary = (Path(build) / filename).read_bytes()
        t.assertEqual(len(binary), expected["size"], filename)
        t.assertEqual(sha256(binary).hexdigest(), expected["sha256"], filename)
        t.vm.add_program(program, binary)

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
    terms = pack("<B10Q", 2, 1000, 500, 50, 0, 75, 10**12, 50, 1, 0, 10_000)
    terms += bytes(t.payer) + bytes(insurance) + bytes(buffer) + bytes(t.payer)
    t.send(Instruction(core, terms, [meta(dex, "w"), meta(market, "sw"), meta(quote), meta(t.payer)]))
    t.assertEqual(t.data(market)[:5], b"MKTP\0")
    t.assertEqual(t.data(market)[16:48], bytes(dex))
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
