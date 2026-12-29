#!/usr/bin/env python3
"""Signed LiteSVM checks for the DAO's LP. Requires solders==0.29.0.

python3 -B scripts/test_futarchy_lp.py --build build -v

The bank supplies pending governance records. System, SPL and the combined
program create the actual accounts. Only differential and negative fixtures
inject account changes to model post-trade snapshots or invalid balances.
"""

import argparse
import unittest
from pathlib import Path
from struct import pack, unpack_from

from solders.account import Account
from solders.instruction import Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM
from solders.token import ID as TOKEN
from solders.token.state import Mint
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError

if __package__:
    from . import test_futarchy as gov, test_futarchy_flow as flow
    from .test_futarchy_claims import meta, replace
else:
    import test_futarchy as gov
    import test_futarchy_flow as flow
    from test_futarchy_claims import meta, replace

BUILD = gov.ROOT / "build"
PROGRAM = gov.PROGRAM
PASS, FAIL = 1, 2
SIZE = 736
BPS = 37


class LP(unittest.TestCase):
    key, create, send = flow.Flow.key, flow.Flow.create, flow.Flow.send
    mint, wallet = flow.Flow.mint, flow.Flow.wallet
    data, balance = flow.Flow.data, flow.Flow.balance

    def setUp(self):
        self.vm = LiteSVM()
        self.vm.add_program_from_file(PROGRAM, BUILD / "futarchy_lp.so")
        self.keys = {}
        self.payer, self.dao, self.alice, self.bob = (self.key() for _ in range(4))
        self.assertIsInstance(self.vm.airdrop(self.payer, 1_000_000_000), TransactionMetadata)
        self.vm.warp_to_slot(gov.END - 1)

    def reject(self, *ix):
        keys = {a.pubkey for i in ix for a in i.accounts}
        before = {k: self.vm.get_account(k) for k in keys}
        signs = {a.pubkey for i in ix for a in i.accounts if a.is_signer} | {self.payer}
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer(ix, self.payer, [self.keys[k] for k in signs],
                                               self.vm.latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), 1232)
        result = self.vm.send_transaction(tx)
        self.assertIsInstance(result, FailedTransactionMetadata)
        self.assertIsInstance(result.err(), TransactionErrorInstructionError)
        self.assertEqual(result.err().index, len(ix) - 1, result)
        self.assertNotIn(result.err().err, (Error.ProgramFailedToComplete,
                                            Error.ComputationalBudgetExceeded), result)
        self.assertIn(f"Program {PROGRAM} invoke [1]", result.meta().logs())
        self.assertEqual({k: self.vm.get_account(k) for k in keys}, before)

    def patch(self, key, offset, payload):
        a = self.vm.get_account(key)
        data = a.data[:offset] + payload + a.data[offset + len(payload):]
        self.vm.set_account(key, Account(a.lamports, data, a.owner, False, a.rent_epoch))

    def start(self, balances=(2_000_003, 1_000_007), minimum=(0, 0)):
        self.pool = self.create(SIZE, PROGRAM)
        self.lp = Pubkey.find_program_address([b"FSPT", bytes(self.pool)], PROGRAM)[0]
        self.mints = [self.mint(self.dao) for _ in balances]
        self.vaults = [self.wallet(m, self.lp, x) for m, x in zip(self.mints, balances)]
        self.treasury = [self.wallet(m, self.dao) for m in self.mints]
        self.send(Instruction(PROGRAM, pack("<BQQQ", 6, BPS, *minimum), [
            meta(self.pool, "sw"), meta(self.dao, "s"),
            *(meta(k) for k in (*self.mints, *self.vaults, *self.treasury, self.lp))]))
        self.assertEqual(unpack_from("<2Q", self.data(self.pool), 432), minimum)
        self.assertEqual(self.pools()[0], (*balances, 0, 0))

    def claims(self, mint):
        record = self.create(176, PROGRAM)
        auth = Pubkey.find_program_address([b"FCLM", bytes(record)], PROGRAM)[0]
        escrow = self.wallet(mint, auth)
        yes, no = self.mint(auth), self.mint(auth)
        self.send(Instruction(PROGRAM, b"\x02", [
            meta(record, "sw"), meta(self.decision), meta(mint), meta(escrow),
            meta(yes), meta(no), meta(auth)]))
        return record, auth, escrow, yes, no

    def proposal(self, outcome=PASS, number=7, end=gov.END, realm=None):
        self.decision, self.proposal_key = self.key(), self.key()
        params = dict(number=number, end=end, realm=realm or self.dao)
        observation = gov.market(101 if outcome == PASS else 100, 100,
                                 key=self.proposal_key, through=end, **params)
        for key, data in [(self.decision, observation), (self.proposal_key, gov.proposal(**params))]:
            self.vm.set_account(key, Account(5_000_000, data, PROGRAM, False, gov.U64_MAX))
        self.claims_by_asset = [self.claims(m) for m in self.mints]
        self.records = [c[0] for c in self.claims_by_asset]
        self.claim_mints = [mint for c in self.claims_by_asset for mint in c[3:]]
        self.lp_wallets = [self.wallet(mint, self.lp) for mint in self.claim_mints]
        custody = [meta(k) for k in (*self.vaults, *self.lp_wallets)]
        self.launch = Instruction(PROGRAM, b"\x0b", [
            meta(self.pool, "w"), meta(self.decision), meta(self.proposal_key),
            *(meta(k) for k in self.records), *custody])
        self.close = Instruction(PROGRAM, b"\x0c", [
            meta(self.pool, "w"), meta(self.decision), *custody])
        self.settle = gov.finalize(self.proposal_key, self.decision)

    def pools(self):
        data = self.data(self.pool)
        return tuple(unpack_from("<4Q", data, offset) for offset in (16, 368, 400))

    def launch_check(self):
        x, y, fx, fy = self.pools()[0]
        keys = (*self.vaults, *self.records, *self.lp_wallets)
        before = [self.data(k) for k in keys]
        self.send(self.launch)
        half = (x // 2, y // 2, 0, 0)
        retained = (x - half[0], y - half[1], fx, fy)
        self.assertEqual(self.pools(), (retained, half, half))
        self.assertEqual(self.data(self.pool)[5], 1)
        bindings = (self.decision, *self.records)
        self.assertEqual(self.data(self.pool)[272:368], b"".join(map(bytes, bindings)))
        self.assertEqual(self.data(self.pool)[448:576], b"".join(map(bytes, self.lp_wallets)))
        self.assertEqual([self.data(k) for k in keys], before)

    def closed(self, expected):
        self.assertEqual(self.data(self.pool)[5], 0)
        self.assertEqual(self.data(self.pool)[272:368], bytes(96))
        self.assertEqual(self.data(self.pool)[448:576], bytes(128))
        self.assertEqual([self.balance(k) for k in self.lp_wallets], [0] * 4)
        self.assertEqual(self.pools(), (expected, (0,) * 4, (0,) * 4))
        self.assertEqual([self.balance(k) for k in self.vaults],
                         [expected[i] + expected[i + 2] for i in range(2)])

    def claim_action(self, asset, data, user, wallets):
        record, auth, escrow, yes, no = self.claims_by_asset[asset]
        x, y, z = wallets
        return Instruction(PROGRAM, data, [
            meta(record, "w"), meta(self.decision), meta(user, "s"), meta(x, "w"),
            meta(self.mints[asset]), meta(escrow, "w"), meta(yes, "w"), meta(y, "w"),
            meta(no, "w"), meta(z, "w"), meta(auth), meta(TOKEN)])

    def position(self, asset, passed, failed):
        """Alice splits actual collateral and transfers claims to LP-owned accounts."""
        amount = max(passed, failed)
        record, auth, escrow, yes, no = self.claims_by_asset[asset]
        mint = self.mints[asset]
        alice = self.wallet(mint, self.alice, amount)
        sources = [self.wallet(m, self.alice) for m in (yes, no)]
        wallets = self.lp_wallets[2 * asset:2 * asset + 2]
        self.send(self.claim_action(asset, pack("<BQ", 3, amount), self.alice, (alice, *sources)))
        for m, src, dst, qty in zip((yes, no), sources, wallets, (passed, failed)):
            if qty:
                self.send(Instruction(TOKEN, pack("<BQB", 12, qty, 6), [
                    meta(src, "w"), meta(m), meta(dst, "w"), meta(self.alice, "s")]))
        self.assertEqual([self.balance(k) for k in wallets], [passed, failed])
        return Instruction(PROGRAM, bytes([13 + asset]), [
            meta(self.pool), meta(self.decision), meta(self.lp), meta(record, "w"),
            meta(self.vaults[asset], "w"), meta(mint), meta(escrow, "w"),
            meta(yes, "w"), meta(wallets[0], "w"), meta(no, "w"), meta(wallets[1], "w"),
            meta(auth), meta(TOKEN), meta(PROGRAM)])

    def redeem_check(self, ix, winner):
        """Both LP claims burn. Only the winner moves collateral into the bound vault."""
        keys = [a.pubkey for a in ix.accounts]
        record, vault, escrow = keys[3], keys[4], keys[6]
        mints, wallets = keys[7:11:2], keys[8:11:2]
        supply = [Mint.from_bytes(self.data(m)).supply for m in mints]
        balances = [self.balance(w) for w in wallets]
        pay = balances[winner - 1]
        cash, locked = self.balance(vault), self.balance(escrow)
        self.send(ix)
        self.assertEqual(self.balance(vault), cash + pay)
        self.assertEqual(self.balance(escrow), locked - pay)
        self.assertEqual(unpack_from("<Q", self.data(record), 8)[0], locked - pay)
        self.assertEqual([self.balance(w) for w in wallets], [0, 0])
        self.assertEqual([Mint.from_bytes(self.data(m)).supply for m in mints],
                         [s - b for s, b in zip(supply, balances)])

    def test_odd_reserves_minimum_reuse_and_replay(self):
        initial = (101, 203, 0, 0)
        self.start(initial[:2], (50, 101))
        for n, winner in enumerate((PASS, FAIL)):
            self.proposal(winner, 7 + n, gov.END + n)
            self.reject(self.close)
            self.reject(self.launch, self.launch)
            self.launch_check()
            self.reject(self.launch)
            self.reject(self.close)
            self.vm.warp_to_slot(gov.END + n)
            self.reject(self.settle, self.close, self.close)
            self.send(self.settle, self.close)
            self.assertEqual(self.data(self.decision)[4], winner)
            self.closed(initial)
            self.reject(self.close)
            self.reject(self.launch)

    def test_fee_assets_excluded_and_collectable(self):
        self.start()
        wallets = [self.wallet(m, self.alice, 100_000) for m in self.mints]
        swaps, sweeps = [], []
        for i, gross in enumerate((10_001, 23_451)):
            j = 1 - i
            swaps.append(Instruction(PROGRAM, pack("<BQQ", 7 + i, gross, 1), [
                meta(self.pool, "w"), meta(self.alice, "s"), meta(wallets[i], "w"),
                meta(self.mints[i]), meta(self.vaults[i], "w"), meta(self.vaults[j], "w"),
                meta(self.mints[j]), meta(wallets[j], "w"), meta(self.lp), meta(TOKEN)]))
            sweeps.append(Instruction(PROGRAM, bytes([9 + i]), [
                meta(self.pool, "w"), meta(self.vaults[i], "w"), meta(self.mints[i]),
                meta(self.treasury[i], "w"), meta(self.lp), meta(TOKEN)]))
        self.send(*swaps)
        funded = self.pools()[0]
        fees = tuple((q * BPS + 9_999) // 10_000 for q in (10_001, 23_451))
        self.assertEqual(funded[2:], fees)
        self.proposal()
        self.launch_check()
        for ix in swaps + sweeps:
            self.reject(ix)
        self.vm.warp_to_slot(gov.END)
        self.send(self.settle, self.close)
        self.closed(funded)
        self.send(*sweeps)
        self.assertEqual(tuple(self.balance(k) for k in self.treasury), fees)
        self.closed((*funded[:2], 0, 0))

    def test_claim_holder_and_dao_share_one_outcome(self):
        self.start()
        initial = self.pools()[0]
        self.proposal(FAIL)
        self.launch_check()
        _, _, escrow, yes, no = self.claims_by_asset[0]
        coin = self.mints[0]
        alice, bob = [[self.wallet(m, user, 151 if m == coin and user == self.alice else 0)
                       for m in (coin, yes, no)] for user in (self.alice, self.bob)]

        self.send(self.claim_action(0, pack("<BQ", 3, 151), self.alice, alice))
        self.send(Instruction(TOKEN, pack("<BQB", 12, 151, 6), [
            meta(alice[2], "w"), meta(no), meta(bob[2], "w"), meta(self.alice, "s")]))
        self.assertEqual(self.balance(escrow), 151)
        self.vm.warp_to_slot(gov.END)
        self.send(self.settle, self.claim_action(0, b"\x05", self.bob, bob))
        self.assertEqual(self.data(self.pool)[5], 1)
        self.send(self.close, self.claim_action(0, b"\x05", self.alice, alice))
        self.assertEqual([self.balance(k) for k in (*alice, *bob, escrow)], [0, 0, 0, 151, 0, 0, 0])
        self.closed(initial)

    def test_lp_burns_both_sides_and_receives_only_winner(self):
        self.start((101, 203))
        for n, winner in enumerate((PASS, FAIL)):
            self.proposal(winner, 7 + n, gov.END + n)
            self.launch_check()
            base = self.position(0, 17, 29)
            loser = self.position(1, 0, 11) if winner == PASS else self.position(1, 11, 0)
            self.reject(base)
            self.vm.warp_to_slot(gov.END + n)
            self.send(self.settle)
            self.reject(self.close)
            self.redeem_check(base, winner)
            self.reject(base)
            # Even the losing balance must be burned before releasing the LP.
            self.reject(self.close)
            self.redeem_check(loser, winner)
            self.send(self.close)
            self.assertEqual(self.pools()[0], (101, 203, 0, 0))
        # Extra SPL claims sent by a user are not automatically added to reserves.
        self.assertEqual([self.balance(k) for k in self.vaults], [101 + 17 + 29, 203])

    def test_lp_redemption_bindings_and_rollback(self):
        self.start()
        self.proposal(FAIL, 6)
        other, other_settle = self.decision, self.settle
        self.proposal()
        self.launch_check()
        base, quote = self.position(0, 43, 7), self.position(1, 19, 0)
        alternate = self.wallet(self.mints[0], self.lp)
        self.vm.warp_to_slot(gov.END)
        self.send(self.settle, other_settle)
        for index, item in [(1, meta(other)), (2, meta(self.alice)),
                            (3, meta(self.records[1], "w")), (4, meta(alternate, "w")),
                            (12, meta(SYSTEM)), (13, meta(SYSTEM))]:
            with self.subTest(index=index):
                self.reject(replace(base, index, item))
        self.reject(Instruction(PROGRAM, b"\x0e", base.accounts))
        self.reject(Instruction(PROGRAM, base.data + b"\x00", base.accounts))
        self.reject(base, replace(quote, 4, meta(self.treasury[1], "w")))
        self.redeem_check(base, PASS)
        self.reject(self.close)
        self.redeem_check(quote, PASS)
        self.send(self.close)
        self.reject(quote)

    def test_lp_wallet_bindings_and_atomic_finalization(self):
        self.start((101, 203))
        self.proposal(FAIL)
        alternates = []
        for i, mint in enumerate(self.claim_mints):
            wrong_owner = self.wallet(mint, self.alice)
            wrong_mint = self.wallet(self.claim_mints[i ^ 1], self.lp)
            for key in (wrong_owner, wrong_mint):
                self.reject(replace(self.launch, 7 + i, meta(key)))
            alternates.append(self.wallet(mint, self.lp))
        self.launch_check()
        # The snapshot includes both assets paid to the DAO in conditional tokens.
        self.patch(self.pool, 400, pack("<2Q", 59, 112))
        base, quote = self.position(0, 3, 9), self.position(1, 5, 11)
        self.vm.warp_to_slot(gov.END)
        for i, key in enumerate(alternates):
            redeem = base if i < 2 else quote
            self.reject(self.settle, replace(redeem, 8 + 2 * (i % 2), meta(key, "w")))
            # Even a valid LP wallet with the same mint cannot replace a recorded one.
            self.reject(self.settle, base, quote, replace(self.close, 4 + i, meta(key)))
        self.send(self.settle, base, quote, self.close)
        self.assertEqual(self.data(self.decision)[4], FAIL)
        self.closed((110, 214, 0, 0))

    def test_release_waits_for_both_assets(self):
        self.start((101, 203))
        self.proposal()
        self.launch_check()
        # Snapshot after users paid the DAO in PASS claims on both assets.
        self.patch(self.pool, 368, pack("<2Q", 55, 114))
        base, quote = self.position(0, 5, 0), self.position(1, 13, 0)
        self.vm.warp_to_slot(gov.END)
        self.send(self.settle)
        self.reject(self.close)
        self.reject(base, self.close)
        self.redeem_check(base, PASS)
        self.reject(self.close)
        self.send(quote, self.close)
        self.closed((106, 216, 0, 0))

    def test_market_vault_and_proposal_bindings(self):
        self.start()
        self.proposal(realm=self.bob)
        foreign, foreign_claim = self.decision, self.records[0]
        self.reject(self.launch)
        self.proposal(FAIL, 6)
        other, other_offer, other_claim = self.decision, self.proposal_key, self.records[1]
        other_settle, other_launch = self.settle, self.launch
        self.proposal()
        for index, key in [(0, self.pool), (1, foreign), (2, other_offer), (3, foreign_claim),
                           (4, other_claim),
                           (3, self.records[1]), (4, self.records[0]),
                           (5, self.treasury[0]), (6, self.treasury[1])]:
            self.reject(replace(self.launch, index, meta(key)))
        self.reject(Instruction(PROGRAM, self.launch.data + b"\0", self.launch.accounts))
        self.launch_check()
        self.reject(other_launch)
        self.vm.warp_to_slot(gov.END)
        self.send(other_settle, self.settle)
        self.reject(replace(self.close, 1, meta(other)))
        self.reject(replace(self.close, 2, meta(self.treasury[0])))
        self.reject(replace(self.close, 3, meta(self.treasury[1])))
        self.send(self.close)

    def test_unsolicited_spl_transfer_does_not_change_the_allocation(self):
        self.start((101, 203))
        self.proposal()
        self.send(Instruction(TOKEN, pack("<BQ", 7, 77), [
            meta(self.mints[0], "w"), meta(self.vaults[0], "w"), meta(self.dao, "s")]))
        self.launch_check()
        self.assertEqual(self.pools()[PASS], (50, 101, 0, 0))
        self.vm.warp_to_slot(gov.END)
        self.send(self.settle, self.close)
        self.assertEqual(self.pools()[0], (101, 203, 0, 0))
        self.assertEqual(self.balance(self.vaults[0]), 178)

    def test_expired_market_cannot_launch(self):
        self.start()
        self.proposal()
        self.vm.warp_to_slot(gov.END)
        self.reject(self.launch)

    def test_underfunded_and_overflow_reject_atomically(self):
        self.start((101, 203))
        self.proposal()
        self.patch(self.vaults[0], 64, pack("<Q", 100))
        self.reject(self.launch)
        self.patch(self.vaults[0], 64, pack("<Q", 101))
        self.launch_check()
        self.vm.warp_to_slot(gov.END)
        self.patch(self.vaults[1], 64, pack("<Q", 202))
        self.reject(self.settle, self.close)
        self.patch(self.vaults[1], 64, pack("<Q", 203))
        self.patch(self.pool, 368, pack("<Q", gov.U64_MAX))
        self.reject(self.settle, self.close)
        self.patch(self.pool, 368, pack("<Q", 50))
        self.send(self.settle, self.close)
        self.closed((101, 203, 0, 0))

    def test_amount_boundaries(self):
        for x, y, minima in [(1, 9, (0, 0)), (9, 1, (0, 0)), (3, 7, (2, 3)), (4, 7, (2, 4))]:
            self.assertIsNone(compare((x, y, 0, 0), minima, PASS))
        high = (gov.U64_MAX, gov.U64_MAX - 1, 0, 0)
        self.assertEqual(compare(high, (0, 0), FAIL)[1], high)

    def test_only_the_winning_reserves_and_fees_return(self):
        # Explicit post-trade fixture. Actual pricing is tested by the Rust comparison.
        after = ((51, 102, 3, 4), (41, 130, 2, 7), (57, 95, 8, 1))
        for outcome, final in [(PASS, (92, 232, 5, 11)), (FAIL, (108, 197, 11, 5))]:
            result = compare((101, 203, 3, 4), (0, 0), outcome, after)
            self.assertEqual(result[1], final)


def compare(spot, minimum, outcome, after=None):
    """Run a pinned Rust vector through signed launch and resolution instructions.

    For Rust post-trade snapshots, seed only the pre-resolution ledgers and
    common SPL reserve. Real SPL splits back the difference between outcomes.
    All further token movements use signed transactions.
    """
    t = LP()
    t.setUp()
    x, y, fx, fy = spot
    t.start((x + fx, y + fy), minimum)
    if fx or fy:
        t.patch(t.pool, 16, pack("<4Q", *spot))
    t.proposal(outcome)
    if x // 2 < max(1, minimum[0]) or y // 2 < max(1, minimum[1]):
        t.reject(t.launch)
        return None
    t.launch_check()
    launched = t.pools()
    redemptions = []
    if after is not None:
        for offset, pool in zip((16, 368, 400), after):
            t.patch(t.pool, offset, pack("<4Q", *pool))
        for i, vault in enumerate(t.vaults):
            cash, yes, no = (p[i] + p[i + 2] for p in after)
            common = cash + min(yes, no)
            t.patch(vault, 64, pack("<Q", common))
            t.patch(t.mints[i], 36, pack("<Q", common))
            if yes != no:
                redemptions.append(t.position(i, max(0, yes - no), max(0, no - yes)))
    t.vm.warp_to_slot(gov.END)
    t.send(t.settle)
    t.assertEqual(t.data(t.decision)[4], outcome)
    for ix in redemptions:
        t.redeem_check(ix, outcome)
    t.send(t.close)
    final = t.pools()[0]
    t.closed(final)
    return launched, final


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
