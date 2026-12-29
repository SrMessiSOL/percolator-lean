#!/usr/bin/env python3
"""Signed SetRate decisions from the Lean AMM through the original Incentives program.

python3 -B scripts/test_futarchy_timed_incentives.py --build build -v

The amounts, one target and two-epoch delay here are test inputs only.
"""
import argparse
import hashlib
import json
import unittest
from pathlib import Path
from struct import pack

from solders.instruction import Instruction
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM
from solders.token import ID as TOKEN
from solders.token.state import Mint
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError

if __package__:
    from . import test_futarchy_timed as timed
else:
    import test_futarchy_timed as timed


gov, live, meta = timed.gov, timed.live, timed.meta
INC = gov.INCENTIVES
SET_RATE, RATE = 2, 7_500
EPOCH_SLOTS, DELAY_EPOCHS, MINT_CAP = 10, 2, 1_000


def address(tag, *seeds):
    return Pubkey.find_program_address([tag, *map(bytes, seeds)], INC)[0]


class Distributor:
    def initialize(self, t):
        self.t = t
        manifest = json.loads((gov.ROOT / "programs.json").read_text(encoding="utf-8"))
        pinned = next(p for p in manifest if p["entry"] == "Percolator.Incentives.entry")
        binary = (timed.BUILD / pinned["file"]).read_bytes()
        t.assertEqual(hashlib.sha256(binary).hexdigest(), pinned["sha256"])
        t.vm.add_program(INC, binary)

        # Hand the existing, funded COIN mint to the distributor before the snapshot.
        self.cfg = t.create(208, INC)
        coin = t.mints[0]
        auth = address(b"incm", self.cfg)
        handoff = Instruction(TOKEN, bytes([6, 0, 1]) + bytes(auth), [meta(coin, "w"), meta(t.dao, "s")])
        init = pack("<B6Q", 0, MINT_CAP, 0, MINT_CAP, EPOCH_SLOTS, DELAY_EPOCHS, 1)
        t.send(handoff, Instruction(INC, init + bytes(gov.PROGRAM) + bytes(t.dao),
                                    [meta(self.cfg, "sw"), meta(coin), meta(auth)]))
        t.assertEqual(Mint.from_bytes(t.data(coin)).mint_authority, auth)
        t.assertEqual(t.data(self.cfg)[:4], b"INCB")

        self.target = address(b"inct", self.cfg, t.pool)
        first = pack("<BB32sQB", 5, 1, bytes(gov.PROGRAM), 10_000, 1)
        t.send(Instruction(INC, first, [meta(self.cfg, "sw"), meta(self.target, "w"),
                                       meta(t.bob, "sw"), meta(SYSTEM), meta(t.pool)]))
        self.initial = pack("<4sB3x32s32s32s13Q", b"INCG", 1, bytes(coin), bytes(gov.PROGRAM),
                            bytes(t.dao), MINT_CAP, 0, MINT_CAP, EPOCH_SLOTS, timed.OPEN,
                            DELAY_EPOCHS, 1, 10_000, 0, 0, 1, 0, 10_000)
        t.assertEqual(t.data(self.cfg), self.initial)

    def application(self):
        t = self.t
        mark = address(b"inca", self.cfg, t.proposal_key)
        return Instruction(INC, bytes([4]), [meta(self.cfg, "w"), meta(t.proposal_key),
                                             meta(mark, "w"), meta(t.bob, "sw"), meta(SYSTEM)])

    def reject(self, replay=False):
        t = self.t
        ix = self.application()
        keys = [a.pubkey for a in ix.accounts]
        before = [t.vm.get_account(k) for k in keys]
        t.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer([ix], t.payer, [t.keys[t.payer], t.keys[t.bob]],
                                               t.vm.latest_blockhash())
        result = t.vm.send_transaction(tx)
        t.assertIsInstance(result, FailedTransactionMetadata)
        t.assertIsInstance(result.err(), TransactionErrorInstructionError)
        t.assertIn(f"Program {INC} invoke [1]", result.meta().logs())
        if replay:
            t.assertNotIn(result.err().err, (Error.ProgramFailedToComplete, Error.ComputationalBudgetExceeded))
        else:
            t.assertEqual(result.err().err, Error.InvalidArgument, result)
        t.assertEqual([t.vm.get_account(k) for k in keys], before)

    def check_rate(self, passed):
        t = self.t
        apply = self.application()
        mark = apply.accounts[2].pubkey
        activation = (gov.END - timed.OPEN) // EPOCH_SLOTS + DELAY_EPOCHS
        t.assertEqual(t.data(self.cfg), self.initial)
        t.assertIsNone(t.vm.get_account(mark))
        proposal = t.data(t.proposal_key)
        if passed:
            t.send(apply)
            expected = self.initial[:168] + pack("<QQ", RATE, activation) + self.initial[184:]
            t.assertEqual(t.data(self.cfg), expected)
            close = gov.END + (DELAY_EPOCHS + 2) * EPOCH_SLOTS
            t.assertEqual(t.vm.get_account(mark).owner, INC)
            t.assertEqual(t.data(mark), pack("<4s4x32s32sQQ32s", b"INCA", bytes(self.cfg),
                                             bytes(t.proposal_key), 0, close, bytes(t.bob)))
            self.reject(replay=True)
        else:
            self.reject()
            t.assertEqual(t.data(self.cfg), self.initial)
            t.assertIsNone(t.vm.get_account(mark))
        t.assertEqual(t.data(t.proposal_key), proposal)

        # Observe the effective cap by opening actual pools on both sides of activation.
        for epoch in (activation - 1, activation):
            t.vm.warp_to_slot(timed.OPEN + epoch * EPOCH_SLOTS)
            pool = address(b"incp", self.target, pack("<Q", epoch))
            t.send(Instruction(INC, pack("<BQ", 1, epoch), [
                meta(self.cfg, "w"), meta(self.target, "w"), meta(pool, "w"),
                meta(t.bob, "sw"), meta(SYSTEM)]))
            cap = MINT_CAP * RATE // 10_000 if passed and epoch == activation else MINT_CAP
            t.assertEqual(t.data(pool), pack("<4s4x32s4Q32s", b"INCP", bytes(self.cfg),
                                             epoch, cap, 0, 0, bytes(self.target)))


class TimedIncentives(unittest.TestCase):
    def test_trades_decide_emission_rate(self):
        for side in (live.PASS, live.FAIL):
            with self.subTest(winner=side):
                distributor = Distributor()
                h = timed.Clocked(kind=SET_RATE, value=RATE, before_proposal=distributor.initialize)
                h.launch()
                h.trade(side, live.BUY, 250_000)
                h.tick(timed.OPEN + timed.INTERVAL)
                h.tick(h.start + timed.INTERVAL)
                h.tick(gov.END - 1)
                yes, no = h.seal()
                self.assertNotEqual(yes, no)
                self.assertEqual(h.t.data(h.t.decision)[5], 0)
                self.assertEqual(h.outcome, side)
                distributor.reject()  # Sealed prices alone do not authorize an application.
                h.finish()
                self.assertEqual(h.t.data(h.t.proposal_key)[4:8],
                                 bytes([side == live.PASS, SET_RATE, 1, side == live.FAIL]))
                distributor.check_rate(side == live.PASS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=timed.BUILD)
    args, remaining = parser.parse_known_args()
    timed.BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
