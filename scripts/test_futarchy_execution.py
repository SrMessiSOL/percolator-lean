#!/usr/bin/env python3
"""Signed LiteSVM decisions on an auction-funded pool, executed by Incentives.

python3 -B scripts/test_futarchy_execution.py --build build -v

The epoch schedule, weights, observation limits and order sizes are test inputs.
No proposal, price, vote, token balance or configuration is injected into the VM.
"""

import argparse
import unittest
from pathlib import Path
from struct import pack, unpack_from

from solders.compute_budget import set_compute_unit_limit
from solders.instruction import Instruction
from solders.message import Message
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError

if __package__:
    from . import test_fee_auctions as auction
    from .futarchy_execution import ADD_TARGET, SET_WEIGHT, SET_RATE, VETO, IncentiveChange
else:
    import test_fee_auctions as auction
    from futarchy_execution import ADD_TARGET, SET_WEIGHT, SET_RATE, VETO, IncentiveChange


PROGRAM, SYSTEM, TOKEN, meta = auction.PROGRAM, auction.SYSTEM, auction.TOKEN, auction.meta
PASS, FAIL = 1, 2
PERIOD = 80


def address(program, tag, *seeds):
    return Pubkey.find_program_address([tag, *map(bytes, seeds)], program)[0]


class Execution(auction.AuctionBank):
    def setUp(self):
        auction.FirstEmission.setUp(self)
        self.create(88, key=self.dao)
        self.bind(2500)
        receipt = auction.FirstEmission.insurance_receipt(self)
        # The insurance target earns 80% of 12,500. Leave room for a second target.
        self.distributor, self.target = auction.FirstEmission.first_claim(
            self, receipt, rate=12_500, weight=8000, limit=2, delay=5)
        self.accrue()
        self.start(5000)
        bid = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.activate_ix())
        self.claim(bid, 2500)
        self.assertEqual(self.balances(self.source, self.dest, self.base_lp, self.quote_lp),
                         (5000, 2500, 5000, 2500))

        self.length, self.origin, self.delay = unpack_from("<3Q", self.data(self.distributor), 128)
        self.assertGreaterEqual((self.delay - 1) * self.length, PERIOD + self.length)
        auth = address(PROGRAM, b"govv", self.dao)
        vault = self.wallet(self.coin, auth)
        self.send(Instruction(PROGRAM, pack("<BQ", 20, PERIOD), [
            meta(self.dao, "sw"), meta(self.coin), meta(vault), meta(auth)]))
        initial = self.balance(self.quote_lp) * 10**12 // self.balance(self.base_lp)
        # Allow observations to follow the new spot price on the second decision.
        self.send(Instruction(PROGRAM, pack("<B6Q", 16, 10, 12, initial, 0, 2 * initial, 0), [
            meta(self.pool, "w"), meta(self.dao, "s")]))

    def send_message(self, message, *, reject_second=False):
        keys = message.account_keys
        signers = keys[:message.header.num_required_signatures]
        if reject_second:
            before = {k: self.vm.get_account(k) for k in keys if k != self.payer}
        self.vm.expire_blockhash()
        tx = Transaction([self.keys[k] for k in signers], message, self.vm.latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), 1232)
        result = self.send_recorded(tx)
        if reject_second:
            self.assertIsInstance(result, FailedTransactionMetadata)
            self.assertIsInstance(result.err(), TransactionErrorInstructionError)
            self.assertEqual(result.err().index, 1, result)
            self.assertEqual(result.err().err, Error.InvalidArgument, result)
            self.assertEqual({k: self.vm.get_account(k) for k in before}, before)
        else:
            self.assertIsInstance(result, TransactionMetadata)

    def decide(self, kind, value, target, side=PASS):
        proposal = self.create(144)
        opened = self.vm.get_clock().slot
        target_kind = 2 if kind == ADD_TARGET else 1
        payload = pack("<BBBQ", 21, kind, target_kind, value) + bytes(target) + bytes(self.ins)
        self.send(Instruction(PROGRAM, payload, [
            meta(self.dao, "w"), meta(proposal, "sw"), meta(self.coin)]))
        self.assertEqual(self.word(proposal, 120), opened + PERIOD)
        self.assertEqual(self.word(proposal, 128), 10_000)
        decision = address(PROGRAM, b"FDEC", proposal)
        self.send(Instruction(PROGRAM, bytes([17]), [
            meta(decision, "w"), meta(self.payer, "sw"), meta(proposal), meta(self.pool), meta(SYSTEM)]))

        records, lp_wallets, assets, trader, claims = [], [], [], [], []
        for mint, vault, funds in ((self.coin, self.base_lp, self.source),
                                   (self.quote, self.quote_lp, self.dest)):
            record = self.create(176)
            auth = address(PROGRAM, b"FCLM", record)
            escrow = self.wallet(mint, auth)
            yes, no = self.mint(auth), self.mint(auth)
            self.send(Instruction(PROGRAM, bytes([2]), [
                meta(record, "sw"), meta(decision), meta(mint), meta(escrow), meta(yes), meta(no), meta(auth)]))
            records.append(record)
            lp_yes, lp_no = self.wallet(yes, self.lp), self.wallet(no, self.lp)
            lp_wallets.extend((lp_yes, lp_no))
            assets.append([meta(record, "w"), meta(vault, "w"), meta(mint), meta(escrow, "w"),
                           meta(yes, "w"), meta(lp_yes, "w"), meta(no, "w"), meta(lp_no, "w"), meta(auth)])
            buy_yes, buy_no = self.wallet(yes, self.alice), self.wallet(no, self.alice)
            trader.append((funds, buy_yes, buy_no))
            claims.append([meta(record, "w"), meta(decision), meta(self.alice, "s"), meta(funds, "w"),
                           meta(mint), meta(escrow, "w"), meta(yes, "w"), meta(buy_yes, "w"),
                           meta(no, "w"), meta(buy_no, "w"), meta(auth), meta(TOKEN)])

        custody = [meta(k) for k in (self.base_lp, self.quote_lp, *lp_wallets)]
        self.send(Instruction(PROGRAM, bytes([11]), [
            meta(self.pool, "w"), meta(decision), meta(proposal), *map(meta, records), *custody]))
        funds = self.balance(self.dest)
        self.send(Instruction(PROGRAM, pack("<BQ", 3, 500), claims[1]))
        self.send(Instruction(PROGRAM, pack("<BQ", 4, 125), claims[1]))
        self.assertEqual(self.balances(*trader[1]), (funds - 375, 375, 375))
        self.send(Instruction(PROGRAM, pack("<BQ", 3, 125), claims[1]))
        self.assertEqual(self.balances(*trader[1]), (funds - 500, 500, 500))
        trade = Instruction(PROGRAM, pack("<BBBQQ", 15, side, 1, 250, 1), [
            meta(self.pool, "w"), meta(decision), meta(self.alice, "s"),
            meta(trader[1][side], "w"), meta(trader[0][side], "w"),
            meta(self.lp), meta(TOKEN), meta(PROGRAM), *assets[1], *assets[0]])
        self.send_message(Message([set_compute_unit_limit(1_400_000), trade], self.payer))
        self.assertEqual(self.balance(trader[1][side]), 250)
        self.assertGreater(self.balance(trader[0][side]), 0)

        for elapsed in (10, 22, PERIOD - 1):
            self.vm.warp_to_slot(opened + elapsed)
            self.send(Instruction(PROGRAM, bytes([18]), [meta(self.pool, "w"), meta(decision)]))
        self.vm.warp_to_slot(opened + PERIOD)
        settle = Instruction(PROGRAM, bytes([0]), [meta(proposal, "w"), meta(decision, "w")])
        self.send(settle, reject=True)
        self.send(Instruction(PROGRAM, bytes([19]), [meta(self.pool), meta(decision, "w")]))
        yes, no, through, yes_hi, no_hi = unpack_from("<5Q", self.data(decision), 88)
        self.assertEqual((self.data(decision)[5], through, yes_hi, no_hi), (0, opened + PERIOD, 0, 0))
        self.assertGreater(min(yes, no), 0)
        winner, loser = (yes, no) if side == PASS else (no, yes)
        self.assertGreater(winner, loser)
        if kind != VETO:
            self.send(self.change(proposal).apply_instruction(self.alice), reject=True)  # Sealing alone cannot authorize a change.
        self.send(settle)
        self.assertEqual(self.data(decision)[4], side)
        self.assertEqual(self.data(proposal)[4:8], bytes([side == PASS, kind, target_kind, side == FAIL]))
        self.send(settle, reject=True)

        # Redeem both sides and restore spot so a veto can use the very same liquidity.
        for i in range(2):
            if any(self.balances(*lp_wallets[2 * i:2 * i + 2])):
                self.send(Instruction(PROGRAM, bytes([13 + i]), [
                    meta(self.pool), meta(decision), meta(self.lp), *assets[i], meta(TOKEN), meta(PROGRAM)]))
        self.send(Instruction(PROGRAM, bytes([12]), [meta(self.pool, "w"), meta(decision), *custody]))
        self.assertEqual(self.data(self.pool)[5], 0)
        for i, wallets in enumerate(trader):
            expected = self.balance(wallets[0]) + self.balance(wallets[side])
            self.send(Instruction(PROGRAM, bytes([5]), claims[i]))
            self.assertEqual(self.balances(*wallets), (expected, 0, 0))
            self.assertEqual(self.word(records[i], 8), 0)
        return proposal

    def change(self, proposal):
        return IncentiveChange(PROGRAM, self.inc, self.distributor, proposal, self.data(proposal))

    def approve(self, kind):
        if kind == ADD_TARGET:
            self.send(Instruction(self.ins, pack("<B2Q", 7, 0, 0), [
                meta(self.buffer, "w"), meta(self.payer, "sw"), meta(self.market), meta(self.dex),
                meta(self.quote), meta(auction.CORE), meta(SYSTEM)]))
            self.added = address(self.inc, b"inct", self.distributor, self.buffer)
            value, target = 2000, self.buffer
        elif kind == SET_WEIGHT:
            value, target = 9000, self.target
        else:
            value, target = 7500, self.distributor
        proposal = self.decide(kind, value, target)
        activate = (self.vm.get_clock().slot - self.origin) // self.length + self.delay
        apply = self.change(proposal).apply_instruction(self.alice)
        self.send(apply)
        self.send(apply, reject=True)
        number = self.word(proposal, 40)
        if kind != ADD_TARGET:
            mark = apply.accounts[2].pubkey
            self.assertEqual(self.data(mark)[8:80], bytes(self.distributor) + bytes(proposal) + pack("<Q", number))
        if kind == SET_RATE:
            self.assertEqual(unpack_from("<5Q", self.data(self.distributor), 160),
                             (10_000, value, activate, 1, number))
        else:
            key = self.added if kind == ADD_TARGET else self.target
            self.assertEqual(unpack_from("<4Q", self.data(key), 104),
                             (0 if kind == ADD_TARGET else 8000, value, activate, number))
            self.assertEqual(self.word(self.distributor, 200), 10_000 if kind == ADD_TARGET else 9000)
        return proposal, activate

    def observe_cap(self, target, epoch, expected):
        self.vm.warp_to_slot(self.origin + epoch * self.length)
        pool = address(self.inc, b"incp", target, pack("<Q", epoch))
        ix = Instruction(self.inc, pack("<BQ", 1, epoch), [
            meta(self.distributor, "w"), meta(target, "w"), meta(pool, "w"),
            meta(self.payer, "sw"), meta(SYSTEM)])
        self.send(ix, reject=expected is None)
        if expected is None:
            self.assertIsNone(self.vm.get_account(pool))
        else:
            self.assertEqual(self.word(pool, 48), expected)
            self.send(ix, reject=True)

    def check_activation(self, kind, expected):
        proposal, activate = self.approve(kind)
        key = self.added if kind == ADD_TARGET else self.target
        self.observe_cap(key, activate - 1, None if kind == ADD_TARGET else 10_000)
        self.observe_cap(key, activate, expected)
        self.send(self.change(proposal).apply_instruction(self.alice), reject=True)

    def test_rate(self):
        self.check_activation(SET_RATE, 7500)

    def test_weight(self):
        self.check_activation(SET_WEIGHT, 11_250)

    def test_add_target(self):
        self.check_activation(ADD_TARGET, 2500)

    def test_fail_cannot_apply(self):
        before = self.data(self.distributor)
        proposal = self.decide(SET_RATE, 7500, self.distributor, FAIL)
        apply = self.change(proposal).apply_instruction(self.alice)
        self.send(apply, reject=True)
        self.assertIsNone(self.vm.get_account(apply.accounts[2].pubkey))
        self.assertEqual(self.data(self.distributor), before)

    def test_veto_before_scheduling_blocks_execution(self):
        before = self.data(self.distributor)
        original = self.decide(SET_RATE, 7500, self.distributor)
        veto = self.decide(VETO, self.word(original, 40), original)
        # There is no pending Incentives record yet. Cancel only the approval.
        self.send(Instruction(PROGRAM, bytes([1]), [meta(veto), meta(original, "w")]))
        self.assertEqual(self.data(original)[4], 2)
        self.send(self.change(original).apply_instruction(self.alice), reject=True)
        self.assertEqual(self.data(self.distributor), before)

    def check_veto(self, kind, *, late=False, side=PASS):
        original = self.data(self.distributor), self.data(self.target)
        proposal, activate = self.approve(kind)
        accounts = [meta(self.distributor, "w"), meta(proposal)]
        if kind == ADD_TARGET:
            accounts += [meta(self.added, "w"), meta(self.alice, "w")]
        elif kind == SET_WEIGHT:
            accounts.append(meta(self.target, "w"))
        revoke = Instruction(self.inc, bytes([(11, 10, 8)[kind]]), accounts)
        self.send(revoke, reject=True)
        veto = self.decide(VETO, self.word(proposal, 40), proposal, side)
        cancel = Instruction(PROGRAM, bytes([1]), [meta(veto), meta(proposal, "w")])
        message = self.change(proposal).veto_message(veto, self.payer, rent_payer=self.alice)
        self.assertEqual(len(message.instructions), 2)
        boundary = self.origin + activate * self.length
        self.assertLess(self.vm.get_clock().slot, boundary)
        if late or side == FAIL:
            if late:
                self.vm.warp_to_slot(boundary)
                # Cancellation must roll back if Incentives refuses an expired veto.
                self.send_message(message, reject_second=True)
            else:
                self.send(cancel, reject=True)
            self.assertEqual(self.data(proposal)[4], 1)
            key = self.added if kind == ADD_TARGET else self.target
            self.observe_cap(key, activate, (2500, 11_250, 7500)[kind])
            return
        self.observe_cap(self.target, activate - 1, 10_000)
        self.vm.warp_to_slot(boundary - 1)
        if kind == ADD_TARGET:
            refund = self.vm.get_balance(self.alice) + self.vm.get_balance(self.added)
        self.send_message(message)
        self.assertEqual(self.data(proposal)[4], 2)
        self.assertEqual((self.data(self.distributor), self.data(self.target)), original)
        if kind == ADD_TARGET:
            self.assertEqual(self.vm.get_balance(self.added) or 0, 0)
            self.assertEqual(self.vm.get_balance(self.alice), refund)
        self.send(cancel, reject=True)
        self.send(revoke, reject=True)
        self.send(self.change(proposal).apply_instruction(self.alice), reject=True)
        self.observe_cap(self.target, activate, 10_000)

    def test_veto_rate(self):
        self.check_veto(SET_RATE)

    def test_veto_weight(self):
        self.check_veto(SET_WEIGHT)

    def test_veto_add_target(self):
        self.check_veto(ADD_TARGET)

    def test_late_rate_veto_rolls_back(self):
        self.check_veto(SET_RATE, late=True)

    def test_late_weight_veto_rolls_back(self):
        self.check_veto(SET_WEIGHT, late=True)

    def test_late_add_target_veto_rolls_back(self):
        self.check_veto(ADD_TARGET, late=True)

    def test_failed_veto_keeps_change(self):
        self.check_veto(SET_RATE, side=FAIL)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--build", type=Path, default=auction.BUILD)
    args, remaining = parser.parse_known_args()
    auction.BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
