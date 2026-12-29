#!/usr/bin/env python3
"""Exercise the Lean three-market program through signed, byte-limited LiteSVM transactions.

python3 -B scripts/test_futarchy_live.py --build build -v

Only governance records and their observations are supplied by the bank. All liquidity,
trader balances, claim inventories, fees and payouts come from executed instructions.
This suite needs solders==0.29.0 and the single futarchy_live.so binary.
"""

import argparse
import unittest
from pathlib import Path
from struct import pack, unpack_from
from unittest.mock import patch

from solders.compute_budget import set_compute_unit_limit
from solders.instruction import Instruction
from solders.litesvm import LiteSVM
from solders.token import ID as TOKEN
from solders.token.state import Mint
from solders.transaction_metadata import TransactionMetadata

if __package__:
    from . import test_futarchy as gov, test_futarchy_lp as lp
    from .test_futarchy_claims import meta, replace
else:
    import test_futarchy as gov
    import test_futarchy_lp as lp
    from test_futarchy_claims import meta, replace


BUILD = lp.BUILD
PROGRAM = gov.PROGRAM
SPOT, PASS, FAIL = 0, 1, 2
SELL, BUY = 0, 1
BUDGET = set_compute_unit_limit(1_400_000)


def branch(pools, outcome):
    """Reserves plus fees when settling one of the two possible outcomes."""
    return tuple(pools[0][i] + pools[outcome][i] for i in range(4))


class History:
    def __init__(self, outcome, balances=(2_000_003, 1_000_007), bps=37):
        t = self.t = lp.LP()
        t.vm, t.keys = LiteSVM(), {}
        t.vm.add_program_from_file(PROGRAM, BUILD / "futarchy_live.so")
        t.payer, t.dao, t.alice, t.bob = (t.key() for _ in range(4))
        t.assertIsInstance(t.vm.airdrop(t.payer, 1_000_000_000), TransactionMetadata)
        t.vm.warp_to_slot(gov.END - 1)
        self.outcome, self.bps = outcome, bps
        with patch.object(lp, "BPS", bps):
            t.start(balances)
        t.proposal(outcome)
        t.launch_check()
        # Alice starts with the same amount in each of the three venues.
        qty = 4 * max(balances)
        self.wallets = []
        for i, mint in enumerate(t.mints):
            yes, no = t.claims_by_asset[i][3:]
            wallets = (t.wallet(mint, t.alice, 2 * qty), t.wallet(yes, t.alice), t.wallet(no, t.alice))
            t.send(t.claim_action(i, pack("<BQ", 3, qty), t.alice, wallets))
            self.wallets.append(wallets)
        self.supply = [b + 2 * qty for b in balances]
        self.check_custody()

    def asset(self, i):
        t = self.t
        record, auth, escrow, yes, no = t.claims_by_asset[i]
        return [meta(record, "w"), meta(t.vaults[i], "w"), meta(t.mints[i]), meta(escrow, "w"),
                meta(yes, "w"), meta(t.lp_wallets[2 * i], "w"), meta(no, "w"),
                meta(t.lp_wallets[2 * i + 1], "w"), meta(auth)]

    def swap(self, market, buy, gross, minimum=1):
        t = self.t
        return Instruction(PROGRAM, pack("<BBBQQ", 15, market, buy, gross, minimum), [
            meta(t.pool, "w"), meta(t.decision), meta(t.alice, "s"),
            meta(self.wallets[buy][market], "w"), meta(self.wallets[1 - buy][market], "w"),
            meta(t.lp), meta(TOKEN), meta(PROGRAM), *self.asset(buy), *self.asset(1 - buy)])

    def check_custody(self):
        t = self.t
        pools = t.pools()
        for i, (record, _, escrow, yes, no) in enumerate(t.claims_by_asset):
            vault = t.balance(t.vaults[i])
            locked = unpack_from("<Q", t.data(record), 8)[0]
            t.assertEqual(locked, t.balance(escrow))
            t.assertEqual(vault + locked + t.balance(self.wallets[i][SPOT]), self.supply[i])
            t.assertEqual(Mint.from_bytes(t.data(t.mints[i])).supply, self.supply[i])
            held = [t.balance(k) for k in t.lp_wallets[2 * i:2 * i + 2]]
            t.assertEqual(min(held), 0, "the LP must merge matched conditional input")
            for side, mint in ((PASS, yes), (FAIL, no)):
                position = held[side - 1]
                t.assertEqual(Mint.from_bytes(t.data(mint)).supply, locked)
                t.assertEqual(position + t.balance(self.wallets[i][side]), locked)
                totals = branch(pools, side)
                t.assertEqual(vault + position, totals[i] + totals[i + 2])
            t.assertEqual(t.balance(t.treasury[i]), 0)

    def trade(self, market, buy, gross, minimum=1):
        t = self.t
        i, j = buy, 1 - buy
        before = t.pools()
        trader = [[t.balance(key) for key in row] for row in self.wallets]
        t.send(BUDGET, self.swap(market, buy, gross, minimum))
        after = t.pools()
        out = t.balance(self.wallets[j][market]) - trader[j][market]
        trader[i][market] -= gross
        trader[j][market] += out
        t.assertEqual([[t.balance(k) for k in row] for row in self.wallets], trader)
        net = gross * (10_000 - self.bps) // 10_000
        direct = net * before[market][j] // (before[market][i] + net)
        t.assertGreaterEqual(out, max(minimum, direct, 1))
        t.assertEqual(after[market][i + 2] - before[market][i + 2], gross - net)
        for p, q in zip(before, after):
            t.assertGreaterEqual(q[0] * q[1], p[0] * p[1])
            t.assertGreater(min(q[:2]), 0)
        for side in (PASS, FAIL):
            old, new = branch(before, side), branch(after, side)
            touched = market in (SPOT, side)
            t.assertEqual(new[i] + new[i + 2], old[i] + old[i + 2] + (gross if touched else 0))
            t.assertEqual(new[j] + new[j + 2], old[j] + old[j + 2] - (out if touched else 0))
        self.check_custody()
        return out, out - direct

    def finish(self):
        t = self.t
        want = branch(t.pools(), self.outcome)
        calls = [t.settle]
        for i in range(2):
            if any(t.balance(k) for k in t.lp_wallets[2 * i:2 * i + 2]):
                calls.append(Instruction(PROGRAM, bytes([13 + i]), [
                    meta(t.pool), meta(t.decision), meta(t.lp), *self.asset(i),
                    meta(TOKEN), meta(PROGRAM)]))
        t.vm.warp_to_slot(gov.END)
        t.send(*calls, t.close)
        t.assertEqual(t.data(t.decision)[4], self.outcome)
        t.closed(want)
        for i, wallets in enumerate(self.wallets):
            trader = t.balance(wallets[SPOT]) + t.balance(wallets[self.outcome])
            t.send(t.claim_action(i, b"\x05", t.alice, wallets))
            t.assertEqual([t.balance(k) for k in wallets], [trader, 0, 0])
            record, _, escrow, yes, no = t.claims_by_asset[i]
            t.assertEqual(t.balance(escrow), 0)
            t.assertEqual(unpack_from("<Q", t.data(record), 8)[0], 0)
            t.assertEqual([Mint.from_bytes(t.data(k)).supply for k in (yes, no)], [0, 0])
            if want[i + 2]:
                t.send(Instruction(PROGRAM, bytes([9 + i]), [
                    meta(t.pool, "w"), meta(t.vaults[i], "w"), meta(t.mints[i]),
                    meta(t.treasury[i], "w"), meta(t.lp), meta(TOKEN)]))
            t.assertEqual(t.balance(t.treasury[i]), want[i + 2])
            t.assertEqual(trader + want[i] + want[i + 2], self.supply[i])
        t.closed((*want[:2], 0, 0))
        return want


class Live(unittest.TestCase):
    def test_three_markets_and_both_outcomes(self):
        trades = [(SPOT, BUY, 51_117), (PASS, SELL, 93_571), (FAIL, SELL, 73_159),
                  (FAIL, BUY, 79_311), (PASS, BUY, 81_012), (SPOT, SELL, 47_009)]
        for outcome in (PASS, FAIL):
            h = History(outcome)
            bonus = sum(h.trade(*order)[1] for order in trades)
            self.assertGreater(bonus, 0)
            h.finish()

    def test_fee_and_rounding(self):
        for bps in (0, 1, 50, 199):
            h = History(PASS, (1_000_003, 1_000_003), bps)
            for market in (SPOT, PASS, FAIL):
                # Below 100 output atoms the internal search has step zero.
                for buy in (SELL, BUY):
                    self.assertEqual(h.trade(market, buy, 79)[1], 0)
            h.finish()

    def test_rejects_slippage_malformed_orders_and_late_swaps(self):
        h = History(FAIL)
        t = h.t
        for market in (SPOT, PASS, FAIL):
            t.reject(BUDGET, h.swap(market, SELL, 0))
            t.reject(BUDGET, h.swap(market, BUY, 13_579, gov.U64_MAX))
        order = h.swap(PASS, BUY, 13_579)
        for data in (order.data[:-1], order.data + b"\0", b"\x0f\x03" + order.data[2:],
                     b"\x0f\x01\x02" + order.data[3:]):
            t.reject(BUDGET, Instruction(PROGRAM, data, order.accounts))
        t.vm.warp_to_slot(gov.END)
        t.reject(BUDGET, order)
        h.finish()
        t.reject(BUDGET, order)

    def test_account_binding_and_rollback(self):
        h = History(PASS)
        t = h.t
        order = h.swap(PASS, BUY, 10_007)
        for index, item in [(1, meta(t.proposal_key)), (2, meta(t.alice)),
                            (3, meta(h.wallets[1][FAIL], "w")), (4, meta(h.wallets[0][FAIL], "w")),
                            (5, meta(t.bob)), (7, meta(t.bob))]:
            with self.subTest(index=index):
                t.reject(BUDGET, replace(order, index, item))
        for offset, asset in ((8, 1), (17, 0)):
            for index, mint in ((1, t.mints[asset]), (5, t.claim_mints[2 * asset]),
                                (7, t.claim_mints[2 * asset + 1])):
                other = t.wallet(mint, t.lp)
                t.reject(BUDGET, replace(order, offset + index, meta(other, "w")))
        h.trade(PASS, BUY, 10_007)
        h.finish()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
