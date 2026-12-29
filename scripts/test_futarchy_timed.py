#!/usr/bin/env python3
"""Run the slot-based Lean oracle, live trading and settlement together.

python3 -B scripts/test_futarchy_timed.py --build build -v

The program opens the realm, snapshots supply in GVRP, creates its FDEC,
reads reserves and the clock, and publishes the two TWAPs. Python computes
expected observations independently. All accounts come from signed transactions.
"""
import argparse
import unittest
from pathlib import Path
from struct import pack, unpack_from

from solders.instruction import Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM
from solders.transaction_metadata import TransactionMetadata

if __package__:
    from . import test_futarchy as gov, test_futarchy_live as live, test_futarchy_lp as lp
    from .test_futarchy_claims import meta, replace
else:
    import test_futarchy as gov
    import test_futarchy_live as live
    import test_futarchy_lp as lp
    from test_futarchy_claims import meta, replace


BUILD = lp.BUILD
PROGRAM = gov.PROGRAM
OPEN, INTERVAL, DELAY = 20, 10, 12
SCALE = 10**12
VENUES = (live.PASS, live.FAIL, live.SPOT)


def limbs(x):
    return x & gov.U64_MAX, x >> 64


def wide(data, offset):
    return int.from_bytes(data[offset:offset + 16], "little")


class Clocked(live.History):
    def __init__(self, initial=SCALE, cap=SCALE // 40, *, kind=1, value=42, before_proposal=None):
        self.initial, self.cap = initial, cap
        self.bps = lp.BPS
        self.start, self.last = OPEN + DELAY, OPEN
        self.observed, self.total = [initial] * 3, [0] * 3
        t = self.t = lp.LP()
        t.vm, t.keys = LiteSVM(), {}
        t.vm.add_program_from_file(PROGRAM, BUILD / "futarchy_timed.so")
        t.payer, t.alice, t.bob = (t.key() for _ in range(3))
        for key, amount in ((t.payer, 1_000_000_000), (t.bob, 50_000_000)):
            t.assertIsInstance(t.vm.airdrop(key, amount), TransactionMetadata)
        t.vm.warp_to_slot(OPEN)
        t.dao = t.create(88, PROGRAM)
        t.start((2_000_003, 2_000_003))
        auth = Pubkey.find_program_address([b"govv", bytes(t.dao)], PROGRAM)[0]
        vault = t.wallet(t.mints[0], auth)
        t.send(Instruction(PROGRAM, pack("<BQ", 20, gov.END - OPEN), [
            meta(t.dao, "sw"), meta(t.mints[0]), meta(vault), meta(auth)]))
        self.funded = [t.wallet(mint, t.alice, 8_000_000) for mint in t.mints]
        if before_proposal is not None:
            before_proposal(t)
        t.proposal_key = t.create(144, PROGRAM)
        self.propose = Instruction(PROGRAM, pack("<BBBQ", 21, kind, 1, value) + bytes(gov.OTHER) * 2,
                                   [meta(t.dao, "w"), meta(t.proposal_key, "sw"), meta(t.mints[0])])
        t.send(self.propose)
        t.assertEqual(unpack_from("<Q", t.data(t.dao), 48), (1,))
        expected = gov.proposal(realm=t.dao, kind=kind, value=value, number=0, end=gov.END)
        t.assertEqual(t.data(t.proposal_key), expected[:128] + pack("<QQ", 10_000_003, 0))
        t.decision = Pubkey.find_program_address([b"FDEC", bytes(t.proposal_key)], PROGRAM)[0]
        self.config = Instruction(PROGRAM, pack("<B6Q", 16, INTERVAL, DELAY,
                                                *limbs(initial), *limbs(cap)),
                                  [meta(t.pool, "w"), meta(t.dao, "s")])
        self.issue = Instruction(PROGRAM, b"\x11", [
            meta(t.decision, "w"), meta(t.bob, "sw"), meta(t.proposal_key), meta(t.pool), meta(SYSTEM)])
        self.tick_ix = Instruction(PROGRAM, b"\x12", [meta(t.pool, "w"), meta(t.decision)])
        self.seal_ix = Instruction(PROGRAM, b"\x13", [meta(t.pool), meta(t.decision, "w")])
        t.settle = gov.finalize(t.proposal_key, t.decision)

    def launch(self, check_issue=False):
        t = self.t
        t.send(self.config)
        t.assertEqual(unpack_from("<6Q", t.data(t.pool), 576),
                      (INTERVAL, DELAY, *limbs(self.initial), *limbs(self.cap)))
        if check_issue:
            t.reject(replace(self.issue, 0, meta(t.key(), "w")))
        t.send(self.issue)
        t.assertEqual(t.vm.get_account(t.decision).owner, PROGRAM)
        t.assertEqual(t.data(t.decision),
                      gov.market(0, 0, number=0, key=t.proposal_key, realm=t.dao, through=0)[:128] + bytes(t.pool) + bytes(8))
        t.claims_by_asset = [t.claims(m) for m in t.mints]
        t.records = [c[0] for c in t.claims_by_asset]
        t.claim_mints = [m for c in t.claims_by_asset for m in c[3:]]
        t.lp_wallets = [t.wallet(m, t.lp) for m in t.claim_mints]
        custody = [meta(k) for k in (*t.vaults, *t.lp_wallets)]
        t.launch = Instruction(PROGRAM, b"\x0b", [
            meta(t.pool, "w"), meta(t.decision), meta(t.proposal_key),
            *(meta(k) for k in t.records), *custody])
        t.close = Instruction(PROGRAM, b"\x0c", [meta(t.pool, "w"), meta(t.decision), *custody])
        t.launch_check()
        self.check_clock()
        self.wallets, self.supply = [], []
        for i, funding in enumerate(self.funded):
            yes, no = t.claims_by_asset[i][3:]
            wallets = (funding, t.wallet(yes, t.alice), t.wallet(no, t.alice))
            t.send(t.claim_action(i, pack("<BQ", 3, 4_000_000), t.alice, wallets))
            self.wallets.append(wallets)
            self.supply.append(10_000_003)
        self.check_custody()

    def check_clock(self):
        data = self.t.data(self.t.pool)
        self.t.assertEqual(unpack_from("<QQ", data, 624), (self.start, self.last))
        for i, venue in enumerate(VENUES):
            off = 640 + 32 * i
            self.t.assertEqual(wide(data, off), self.observed[venue])
            self.t.assertEqual(wide(data, off + 16), self.total[venue])

    def tick(self, slot):
        t = self.t
        t.vm.warp_to_slot(slot)
        pools = t.pools()
        if slot >= self.last + INTERVAL:
            elapsed = max(0, slot - max(self.start, self.last))
            for venue, (base, quote, _, _) in enumerate(pools):
                prior = self.observed[venue]
                self.total[venue] = (self.total[venue] + prior * elapsed) % (1 << 128)
                price = quote * SCALE // base
                self.observed[venue] = max(prior - self.cap, min(price, prior + self.cap))
            self.last = slot
        t.send(self.tick_ix)
        t.assertEqual(t.pools(), pools)
        self.check_clock()

    def seal(self, slot=gov.END):
        t = self.t
        t.vm.warp_to_slot(slot)
        t.reject(t.settle)
        t.send(self.seal_ix)
        values = [(self.total[k] + self.observed[k] * (gov.END - max(self.start, self.last))) % (1 << 128)
                  // (gov.END - self.start) for k in (live.PASS, live.FAIL)]
        gap = self.last <= self.start or not (self.total[live.PASS] and self.total[live.FAIL])
        t.assertEqual(t.data(t.decision),
                      gov.market(*values, number=0, gap=gap, key=t.proposal_key, realm=t.dao,
                                 through=gov.END)[:128] + bytes(t.pool) + bytes(8))
        self.outcome = live.PASS if not gap and values[0] > values[1] > 0 else live.FAIL
        return values


class Timed(unittest.TestCase):
    def test_real_trades_select_the_winner(self):
        for side in (live.PASS, live.FAIL):
            h = Clocked()
            h.launch()
            t = h.t
            h.trade(side, live.BUY, 250_000)
            h.tick(OPEN + 9)  # Too early to advance the clock.
            t.vm.warp_to_slot(OPEN + INTERVAL)
            t.reject(live.BUDGET, h.swap(live.SPOT, live.SELL, 4_321))
            h.tick(OPEN + INTERVAL)  # New observation, no weight before the start.
            self.assertEqual(h.total, [0, 0, 0])
            self.assertEqual(h.observed[side], h.initial + h.cap)
            h.trade(live.SPOT, live.SELL, 4_321)
            h.tick(OPEN + INTERVAL)
            h.tick(42)
            h.tick(71)
            h.tick(gov.END - 1)
            # A last-slot trade moves reserves without rewriting historical prices.
            h.trade(3 - side, live.BUY, 900_000)
            x, y = t.pools()[side][:2]
            u, v = t.pools()[3 - side][:2]
            self.assertGreater(v * x, y * u)
            h.tick(gov.END - 1)
            t.reject(h.seal_ix)
            yes, no = h.seal()
            self.assertNotEqual(yes, no)
            self.assertEqual(h.outcome, side)
            h.finish()
            self.assertEqual(t.data(t.proposal_key)[4], int(side == live.PASS))
            self.assertEqual(t.data(t.proposal_key)[7], int(side == live.FAIL))

    def test_only_pre_delay_price_cannot_pass_even_when_higher(self):
        h = Clocked()
        h.launch()
        h.trade(live.PASS, live.BUY, 250_000)
        h.tick(OPEN + INTERVAL)
        yes, no = h.seal()
        self.assertGreater(yes, no)
        self.assertEqual(h.t.data(h.t.decision)[5], 1)
        self.assertEqual(h.outcome, live.FAIL)
        h.finish()

    def test_missing_trades_extend_initial_price_to_tie(self):
        h = Clocked()
        h.launch()
        self.assertEqual(h.seal(), [SCALE, SCALE])
        self.assertEqual(h.outcome, live.FAIL)
        h.finish()

    def test_one_transaction_observes_then_trades(self):
        h = Clocked()
        h.launch()
        t = h.t
        t.vm.warp_to_slot(42)
        order = h.swap(live.PASS, live.BUY, 250_000)
        t.reject(live.BUDGET, order)
        t.send(live.BUDGET, h.tick_ix, order)
        h.last = 42
        h.total = [SCALE * (42 - h.start)] * 3
        h.check_clock()
        h.check_custody()
        self.assertLess(t.pools()[live.PASS][0], 1_000_001)
        self.assertEqual(h.seal(), [SCALE, SCALE])
        self.assertEqual(t.data(t.decision)[5], 0)
        h.finish()

    def test_late_seal_stops_at_deadline_and_preserves_high_limbs(self):
        h = Clocked(initial=(1 << 64) + SCALE, cap=10**10)
        h.launch()
        h.tick(45)
        h.tick(69)
        t = h.t
        t.vm.warp_to_slot(gov.END + 50)
        t.reject(h.tick_ix)
        t.reject(live.BUDGET, h.swap(live.PASS, live.BUY, 20_000))
        yes, no = h.seal(gov.END + 50)
        self.assertGreater(yes, gov.U64_MAX)
        self.assertEqual(yes, no)
        # This proposal had no LP trades or outstanding LP claims.
        t.send(t.settle, t.close)
        t.closed((2_000_003, 2_000_003, 0, 0))
        self.assertEqual(t.data(t.decision)[4], live.FAIL)

    def test_configuration_authority_pda_and_replays(self):
        h = Clocked()
        t = h.t
        t.reject(h.propose)
        t.reject(replace(h.config, 1, meta(t.bob, "s")))
        t.reject(replace(h.config, 1, meta(t.dao)))
        t.reject(Instruction(PROGRAM, b"\x10" + bytes(8) + h.config.data[9:], h.config.accounts))
        t.reject(Instruction(PROGRAM, h.config.data[:33] + bytes(16), h.config.accounts))
        h.launch(check_issue=True)
        t.reject(h.config)
        t.reject(h.issue)
        t.reject(replace(h.tick_ix, 1, meta(t.proposal_key)))
        t.reject(Instruction(PROGRAM, h.tick_ix.data + bytes(8), h.tick_ix.accounts))
        t.vm.warp_to_slot(gov.END)
        t.reject(Instruction(PROGRAM, h.seal_ix.data + bytes(16), h.seal_ix.accounts))
        h.seal()
        h.finish()
        t.reject(h.seal_ix)
        t.reject(t.settle)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
