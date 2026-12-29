#!/usr/bin/env python3
"""Requires solders==0.29.0.

python3 -B scripts/test_futarchy.py build/futarchy.so [--incentives build/incentives_module.so]
"""

import argparse
import hashlib
import json
import unittest
from pathlib import Path
from struct import pack

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError


ROOT = Path(__file__).resolve().parents[1]
ELF = ROOT / "build" / "futarchy.so"
INCENTIVES_ELF = None
END = 100
U64_MAX = (1 << 64) - 1
U128_MAX = (1 << 128) - 1
# Equal prefixes exercise comparisons of the entire public key.
PROGRAM, REALM, PROPOSAL, MARKET, VETO, OTHER, SECOND_MARKET, INCENTIVES, CONFIG = (
    Pubkey.from_bytes(bytes(range(31)) + bytes([n])) for n in range(9)
)


def proposal(*, passed=0, failed=0, kind=1, realm=REALM, number=7, target=OTHER,
             value=42, end=END):
    # GovProposal. Keep nonzero payload fields so a wider status store is visible.
    return pack("<4sBBBB32sQ32s32sQQQQ", b"GVRP", passed, kind, 1, failed, bytes(realm),
                number, bytes(target), bytes(OTHER), value, end, 1_000_000, 123)


def veto_record(*, passed=1, failed=0, kind=3, target=PROPOSAL):
    return proposal(passed=passed, failed=failed, kind=kind, number=8, target=target, value=7)


def market(up=101, down=100, *, gap=0, key=PROPOSAL, realm=REALM, number=7,
           end=END, through=END, reserved=0):
    # FDEC stores both TWAP low limbs before coveredThrough, then both high limbs.
    return pack("<4sBBH32s32s7Q", b"FDEC", 0, gap, reserved, bytes(key), bytes(realm),
                number, end, up & U64_MAX, down & U64_MAX, through, up >> 64, down >> 64) + bytes(40)


def status(data, value):
    return data[:4] + bytes([value]) + data[5:]


def finalize(key=PROPOSAL, decision=MARKET):
    return Instruction(PROGRAM, b"\x00", [
        AccountMeta(key, False, True), AccountMeta(decision, False, True),
    ])


APPLY_VETO = Instruction(PROGRAM, b"\x01", [
    AccountMeta(VETO, False, False), AccountMeta(PROPOSAL, False, True),
])


class Futarchy(unittest.TestCase):
    def setUp(self):
        self.vm = LiteSVM()
        self.vm.add_program_from_file(PROGRAM, ELF)
        self.payer = Keypair()
        self.assertIsInstance(self.vm.airdrop(self.payer.pubkey(), 100_000_000),
                              TransactionMetadata)
        self.vm.warp_to_slot(END)

    def seed(self, key, data, owner=PROGRAM):
        self.vm.set_account(key, Account(5_000_000, data, owner, False, U64_MAX))

    def check_account(self, key, data, owner=PROGRAM):
        self.assertEqual(self.vm.get_account(key), Account(5_000_000, data, owner, False, U64_MAX))

    def send(self, *instructions):
        # Replays must reach the program, not hit the bank's duplicate-signature cache.
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer(
            instructions, self.payer.pubkey(), [self.payer], self.vm.latest_blockhash()
        )
        return self.vm.send_transaction(tx)

    def reject(self, *instructions, error=Error.InvalidAccountData):
        keys = {a.pubkey for ix in instructions for a in ix.accounts}
        before = {k: self.vm.get_account(k) for k in keys}
        result = self.send(*instructions)
        self.assertIsInstance(result, FailedTransactionMetadata)
        self.assertIsInstance(result.err(), TransactionErrorInstructionError)
        self.assertEqual(result.err().index, len(instructions) - 1, result)
        self.assertEqual(result.err().err, error, result)
        self.assertEqual({k: self.vm.get_account(k) for k in keys}, before)

    def test_settlement_and_replay(self):
        for up, down, gap, outcome in [
            (101, 100, 0, 1), (U64_MAX, U64_MAX - 1, 0, 1),
            (100, 101, 0, 2), (100, 100, 0, 2), (U64_MAX, U64_MAX, 0, 2),
            (0, 100, 0, 2), (100, 0, 0, 2), (0, 0, 0, 2), (101, 100, 1, 2),
            (1 << 64, U64_MAX, 0, 1), (U64_MAX, 1 << 64, 0, 2),
            (2 << 64, 1 << 64, 0, 1), (1 << 64, 0, 0, 2),
            (U128_MAX, U128_MAX - 1, 0, 1), (U128_MAX - 1, U128_MAX, 0, 2),
            (U128_MAX, U128_MAX, 0, 2), (U128_MAX, U128_MAX - 1, 1, 2),
        ]:
            with self.subTest(up=up, down=down, gap=gap):
                p, m = proposal(), market(up, down, gap=gap)
                self.seed(PROPOSAL, p)
                self.seed(MARKET, m)
                self.assertIsInstance(self.send(finalize()), TransactionMetadata)
                expected = proposal(passed=1) if outcome == 1 else proposal(failed=1)
                self.check_account(PROPOSAL, expected)
                self.check_account(MARKET, status(m, outcome))
                self.reject(finalize())

    def test_loss_cannot_be_reversed_by_a_second_market(self):
        self.seed(PROPOSAL, proposal())
        self.seed(MARKET, market(99, 100))
        self.seed(SECOND_MARKET, market(101, 100))
        self.assertIsInstance(self.send(finalize()), TransactionMetadata)
        self.reject(finalize(decision=SECOND_MARKET))
        self.check_account(PROPOSAL, proposal(failed=1))
        self.check_account(MARKET, status(market(99, 100), 2))

    def test_atomic_rollback(self):
        self.seed(PROPOSAL, proposal())
        self.seed(MARKET, market())
        # The second instruction sees settlement. Its failure rolls back both writes.
        self.reject(finalize(), finalize())

    def test_finalize_guards(self):
        p, m = proposal(), market()
        for reason, prop, decision in [
            ("early", proposal(end=END + 1), market(end=END + 1, through=END + 1)),
            ("zero end", proposal(end=0), market(end=0, through=0)),
            ("incomplete", p, market(through=END - 1)),
            ("overrun", p, market(through=END + 1)),
            ("wrong end", proposal(end=END - 1), m),
            ("wrong key", p, market(key=OTHER)),
            ("wrong realm", p, market(realm=OTHER)),
            ("wrong id", p, market(number=8)),
            ("invalid kind", proposal(kind=4), m),
            ("invalid gap", p, market(gap=2)),
            ("reserved bits", p, market(reserved=0x8000)),
            ("passed", proposal(passed=1), m),
            ("vetoed", proposal(passed=2), m),
            ("market already settled", p, status(m, 1)),
            ("bad proposal tag", b"X" + p[1:], m),
            ("bad market tag", p, b"X" + m[1:]),
            ("short proposal", p[:-1], m),
            ("missing TWAP high limbs", p, m[:112]),
            ("long market", p, m + b"X"),
        ]:
            with self.subTest(reason=reason):
                self.seed(PROPOSAL, prop)
                self.seed(MARKET, decision)
                self.reject(finalize())

    def test_account_constraints(self):
        for foreign in (PROPOSAL, MARKET):
            with self.subTest(foreign=foreign):
                self.seed(PROPOSAL, proposal(), OTHER if foreign == PROPOSAL else PROGRAM)
                self.seed(MARKET, market(), OTHER if foreign == MARKET else PROGRAM)
                self.reject(finalize(), error=Error.IllegalOwner)
        self.seed(PROPOSAL, proposal())
        self.seed(MARKET, market())
        accounts = finalize().accounts
        self.reject(Instruction(PROGRAM, b"\xff", accounts), error=Error.InvalidInstructionData)
        self.reject(Instruction(PROGRAM, b"\x00\x01", accounts), error=Error.InvalidInstructionData)
        self.reject(Instruction(PROGRAM, b"\x00", accounts[:1]), error=Error.NotEnoughAccountKeys)
        self.reject(finalize(decision=PROPOSAL), error=Error.InvalidArgument)
        for readonly in (PROPOSAL, MARKET):
            metas = [AccountMeta(a.pubkey, False, a.pubkey != readonly) for a in accounts]
            self.reject(Instruction(PROGRAM, b"\x00", metas))

    def test_veto_requires_a_winning_decision(self):
        target = proposal(passed=1)
        for up, won in [(99, False), (101, True)]:
            with self.subTest(up=up):
                self.seed(PROPOSAL, target)
                self.seed(VETO, veto_record(passed=0))
                self.seed(MARKET, market(up, key=VETO, number=8))
                self.assertIsInstance(self.send(finalize(VETO)), TransactionMetadata)
                if won:
                    self.assertIsInstance(self.send(APPLY_VETO), TransactionMetadata)
                self.check_account(VETO, veto_record(passed=int(won), failed=int(not won)))
                expected = status(target, 2) if won else target
                self.check_account(PROPOSAL, expected)
                self.reject(APPLY_VETO)

    def test_veto_guards(self):
        target = proposal(passed=1)
        veto = veto_record()
        self.seed(VETO, veto, owner=OTHER)
        self.seed(PROPOSAL, target)
        self.reject(APPLY_VETO, error=Error.IllegalOwner)
        for reason, source, dest in [
            ("wrong realm", veto, proposal(passed=1, realm=OTHER)),
            ("wrong target key", veto_record(target=OTHER), target),
            ("wrong target id", veto, proposal(passed=1, number=9)),
            ("target is veto", veto, proposal(passed=1, kind=3)),
            ("invalid target kind", veto, proposal(passed=1, kind=4)),
            ("target open", veto, proposal()),
            ("target failed", veto, proposal(passed=1, failed=1)),
            ("veto open", veto_record(passed=0), target),
            ("veto failed", veto_record(failed=1), target),
            ("veto revoked", veto_record(passed=2), target),
            ("source not veto", veto_record(kind=1), target),
        ]:
            with self.subTest(reason=reason):
                self.seed(VETO, source)
                self.seed(PROPOSAL, dest)
                self.reject(APPLY_VETO)

    def test_incentives_cancels_pending_rate(self):
        if INCENTIVES_ELF is None:
            self.skipTest("provide --incentives to run the cross-program test")
        programs = json.loads((ROOT / "programs.json").read_text(encoding="utf-8"))
        pinned = next(p for p in programs if p["entry"] == "Percolator.Incentives.entry")
        binary = INCENTIVES_ELF.read_bytes()
        self.assertEqual(hashlib.sha256(binary).hexdigest(), pinned["sha256"])
        self.vm.add_program(INCENTIVES, binary)

        # At slot 100 this config is in epoch 5. Proposal 7 changes the rate in epoch 7.
        cfg = pack("<4sB3x32s32s32s13Q", b"INCG", 1, bytes(OTHER), bytes(PROGRAM),
                   bytes(REALM), 100, 1, 1000, 10, 50, 2, 8, 10_000, 7_500, 7, 1, 7, 250)
        target = proposal(passed=1, kind=2, value=7_500, end=END - 1)
        self.seed(CONFIG, cfg, INCENTIVES)
        self.seed(PROPOSAL, target)
        self.seed(VETO, veto_record(passed=0))
        self.seed(MARKET, market(key=VETO, number=8))
        cancel_rate = Instruction(INCENTIVES, b"\x08", [
            AccountMeta(CONFIG, False, True), AccountMeta(PROPOSAL, False, False),
        ])
        self.reject(cancel_rate, error=Error.InvalidArgument)
        result = self.send(finalize(VETO), APPLY_VETO, cancel_rate)
        self.assertIsInstance(result, TransactionMetadata)
        self.check_account(VETO, veto_record())
        self.check_account(PROPOSAL, status(target, 2))
        # Only pendingMintBps, pendingMintActivateEpoch and pendingMintPropId clear.
        cleared = cfg[:168] + bytes(16) + cfg[184:192] + bytes(8) + cfg[200:]
        self.check_account(CONFIG, cleared, INCENTIVES)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="?", default=ELF)
    parser.add_argument("--incentives", type=Path)
    args, remaining = parser.parse_known_args()
    ELF, INCENTIVES_ELF = args.program, args.incentives
    unittest.main(argv=[__file__, *remaining])
