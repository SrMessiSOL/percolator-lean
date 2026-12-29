#!/usr/bin/env python3
"""Signed LiteSVM tests for conditional SPL vaults. Requires solders==0.29.0.

python3 -B scripts/test_futarchy_claims.py build/futarchy_claims.so -v

The bank supplies proposal and observation records, mints and initial balances.
The compiled program initializes each vault, settles the decision and pays claims.
"""

import argparse
import unittest
from pathlib import Path
from struct import pack

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.token import ID as TOKEN
from solders.token.associated import get_associated_token_address as ata
from solders.token.state import Mint, TokenAccount, TokenAccountState
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError

if __package__:
    from . import test_futarchy as gov
else:
    import test_futarchy as gov


ELF = gov.ROOT / "build" / "futarchy_claims.so"
SIZE, START = 176, 1_000
SPLIT, MERGE, REDEEM = 3, 4, 5
PASS, FAIL = 1, 2
A, B = 0, 1


def meta(key, flags=""):
    return AccountMeta(key, "s" in flags, "w" in flags)


def replace(ix, index, item):
    accounts = ix.accounts
    accounts[index] = item
    return Instruction(gov.PROGRAM, ix.data, accounts)


class Vault:
    def __init__(self, bank, decimals):
        self.bank, self.decimals = bank, decimals
        signer = Keypair()
        bank.signers.append(signer)
        self.key = signer.pubkey()
        self.auth, self.bump = Pubkey.find_program_address([b"FCLM", bytes(self.key)], gov.PROGRAM)
        bank.send(create_account(dict(
            from_pubkey=bank.payer.pubkey(), to_pubkey=self.key, space=SIZE,
            lamports=bank.vm.minimum_balance_for_rent_exemption(SIZE), owner=gov.PROGRAM,
        )))
        self.mints = [Pubkey.new_unique() for _ in range(3)]
        self.vault = ata(self.auth, self.mints[0])
        self.keys = [gov.MARKET, self.mints[0], self.vault, *self.mints[1:]]
        self.wallets = [[ata(user, m) for m in self.mints] for user in bank.users]
        bank.seed(self.mints[0], Mint(None, 2 * START, decimals, True))
        bank.token(self.vault, self.mints[0], self.auth, 0)
        for mint in self.mints[1:]:
            bank.seed(mint, Mint(self.auth, 0, decimals, True))
        for i, user in enumerate(bank.users):
            for j, mint in enumerate(self.mints):
                bank.token(self.wallets[i][j], mint, user, START if j == 0 else 0)

    def initialize(self):
        return Instruction(gov.PROGRAM, b"\x02", [
            meta(self.key, "sw"), *(meta(k) for k in self.keys), meta(self.auth),
        ])

    def action(self, op, user=A, amount=None):
        data = bytes([op]) if amount is None else pack("<BQ", op, amount)
        underlying, passed, failed = self.wallets[user]
        return Instruction(gov.PROGRAM, data, [
            meta(self.key, "w"), meta(gov.MARKET), meta(self.bank.users[user], "s"),
            meta(underlying, "w"), meta(self.mints[0]), meta(self.vault, "w"),
            meta(self.mints[PASS], "w"), meta(passed, "w"),
            meta(self.mints[FAIL], "w"), meta(failed, "w"), meta(self.auth), meta(TOKEN),
        ])

    def transfer(self, side, sender, amount):
        # SPL TransferChecked between the two holders, independent of the vault program.
        return Instruction(TOKEN, pack("<BQB", 12, amount, self.decimals), [
            meta(self.wallets[sender][side], "w"), meta(self.mints[side]),
            meta(self.wallets[1 - sender][side], "w"), meta(self.bank.users[sender], "s"),
        ])

    def check(self, alice, bob):
        """Expected balances for each user in order of underlying, PASS, FAIL."""
        bank = self.bank
        locked = 2 * START - alice[0] - bob[0]
        header = pack("<4sB3xQ", b"FCLM", self.bump, locked)
        bank.assertEqual(bank.data(self.key), header + b"".join(map(bytes, self.keys)))
        bank.assertEqual(TokenAccount.from_bytes(bank.data(self.vault)).amount, locked)
        for j, mint in enumerate(self.mints):
            supply = alice[j] + bob[j] + (locked if j == 0 else 0)
            bank.assertEqual(Mint.from_bytes(bank.data(mint)).supply, supply)
            for i, expected in enumerate((alice, bob)):
                token = TokenAccount.from_bytes(bank.data(self.wallets[i][j]))
                bank.assertEqual((token.mint, token.owner, token.amount),
                                 (mint, bank.users[i], expected[j]))


class Claims(unittest.TestCase):
    def setUp(self):
        self.vm = LiteSVM()
        self.vm.add_program_from_file(gov.PROGRAM, ELF)
        self.payer = Keypair()
        self.signers = [Keypair(), Keypair()]
        self.users = [k.pubkey() for k in self.signers]
        self.assertIsInstance(self.vm.airdrop(self.payer.pubkey(), 100_000_000),
                              TransactionMetadata)
        self.vm.warp_to_slot(gov.END - 1)
        self.seed(gov.PROPOSAL, gov.proposal(), gov.PROGRAM)
        self.seed(gov.MARKET, gov.market(), gov.PROGRAM)
        self.coin = Vault(self, 9)

    def seed(self, key, value, owner=TOKEN):
        self.vm.set_account(key, Account(5_000_000, bytes(value), owner, False, gov.U64_MAX))

    def token(self, key, mint, owner, amount):
        self.seed(key, TokenAccount(mint, owner, amount, None, TokenAccountState.Initialized,
                                    None, 0))

    def data(self, key):
        return self.vm.get_account(key).data

    def send(self, *instructions, reject=False, calls=None):
        required = {a.pubkey for ix in instructions for a in ix.accounts if a.is_signer}
        signers = [k for k in self.signers if k.pubkey() in required]
        if reject:
            keys = {a.pubkey for ix in instructions for a in ix.accounts}
            before = {k: self.vm.get_account(k) for k in keys}
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer(instructions, self.payer.pubkey(),
                                               [self.payer, *signers], self.vm.latest_blockhash())
        result = self.vm.send_transaction(tx)
        if reject:
            self.assertIsInstance(result, FailedTransactionMetadata)
            self.assertIsInstance(result.err(), TransactionErrorInstructionError)
            self.assertEqual(result.err().index, len(instructions) - 1, result)
            self.assertNotIn(result.err().err, (Error.ProgramFailedToComplete,
                                                Error.ComputationalBudgetExceeded), result)
            self.assertEqual({k: self.vm.get_account(k) for k in keys}, before)
            result = result.meta()
            self.assertIn(f"Program {gov.PROGRAM} invoke [1]", result.logs())
        else:
            self.assertIsInstance(result, TransactionMetadata)
        if calls is not None:
            self.assertEqual(result.logs().count(f"Program {TOKEN} invoke [2]"), calls, result)

    def settle(self, winner):
        before = self.data(gov.MARKET)
        self.vm.warp_to_slot(gov.END)
        self.send(gov.finalize())
        self.assertEqual(self.data(gov.MARKET), gov.status(before, winner))
        self.assertEqual(self.data(gov.PROPOSAL), gov.proposal(passed=int(winner == PASS),
                                                             failed=int(winner == FAIL)))

    def test_exchange_pass_coin_for_pass_usdc(self):
        coin, usdc = self.coin, Vault(self, 6)
        self.send(coin.initialize(), usdc.initialize())
        self.send(coin.action(SPLIT, A, 200), usdc.action(SPLIT, B, 300), calls=6)
        self.send(coin.action(MERGE, A, 20), usdc.action(MERGE, B, 50), calls=6)
        self.send(coin.transfer(PASS, A, 90), usdc.transfer(PASS, B, 65))
        coin.check((820, 90, 180), (1000, 90, 0))
        usdc.check((1000, 65, 0), (750, 185, 250))
        self.settle(PASS)
        self.send(coin.action(REDEEM, A), usdc.action(REDEEM, A), calls=6)
        coin.check((910, 0, 0), (1000, 90, 0))
        usdc.check((1065, 0, 0), (750, 185, 250))
        self.send(coin.action(REDEEM, A), reject=True)
        self.send(coin.action(REDEEM, B), usdc.action(REDEEM, B), calls=6)
        coin.check((910, 0, 0), (1090, 0, 0))
        usdc.check((1065, 0, 0), (935, 0, 0))

    def fail_case(self, up):
        self.seed(gov.MARKET, gov.market(up, 100), gov.PROGRAM)
        v = self.coin
        self.send(v.initialize())
        self.send(v.action(SPLIT, A, 450), calls=3)
        self.send(v.transfer(FAIL, A, 450))
        v.check((550, 450, 0), (1000, 0, 450))
        self.settle(FAIL)
        # The loser can clear all PASS tokens without consuming the winner's collateral.
        self.send(v.action(REDEEM, A), calls=3)
        v.check((550, 0, 0), (1000, 0, 450))
        self.send(v.action(REDEEM, B), calls=3)
        v.check((550, 0, 0), (1450, 0, 0))
        self.send(v.action(REDEEM, B), reject=True)

    def test_fail(self):
        self.fail_case(99)

    def test_tie(self):
        self.fail_case(100)

    def test_phase_and_amount_guards(self):
        v = self.coin
        self.send(v.initialize())
        self.send(v.initialize(), reject=True)
        for op in (SPLIT, MERGE):
            self.send(v.action(op, A, 0), reject=True)
            self.send(v.action(op), reject=True)
        self.send(v.action(SPLIT, A, 10))
        self.send(v.action(REDEEM), reject=True)
        self.settle(PASS)
        self.send(Vault(self, 6).initialize(), reject=True)
        for op in (SPLIT, MERGE):
            self.send(v.action(op, A, 1), reject=True)
        self.send(v.action(REDEEM, A, 1), reject=True)
        self.send(v.action(REDEEM, B), reject=True)
        self.send(v.action(REDEEM))
        v.check((1000, 0, 0), (1000, 0, 0))

    def test_mint_constraints(self):
        v = self.coin
        ix = v.initialize()
        for index, item in [(0, meta(v.key, "w")), (3, meta(v.wallets[A][0])),
                            (4, meta(v.mints[FAIL])), (6, meta(gov.OTHER))]:
            self.send(replace(ix, index, item), reject=True)
        for mint in v.mints[1:]:
            for state in [Mint(gov.OTHER, 0, 9, True), Mint(v.auth, 1, 9, True),
                          Mint(v.auth, 0, 6, True), Mint(v.auth, 0, 9, True, gov.OTHER)]:
                with self.subTest(mint=mint, state=state):
                    self.seed(mint, state)
                    self.send(ix, reject=True)
            self.seed(mint, Mint(v.auth, 0, 9, True))
        self.send(ix)
        v.check((1000, 0, 0), (1000, 0, 0))

    def test_account_bindings(self):
        v = self.coin
        self.send(v.initialize())
        self.seed(gov.SECOND_MARKET, gov.market(), gov.PROGRAM)
        ix = v.action(SPLIT, A, 125)
        for slot, item in [(1, meta(gov.SECOND_MARKET)), (2, meta(self.users[A])),
                           (3, meta(v.wallets[B][0], "w")), (5, meta(v.wallets[A][0], "w")),
                           (7, meta(v.wallets[B][1], "w")), (8, meta(v.mints[PASS], "w")),
                           (10, meta(gov.OTHER)), (11, meta(gov.OTHER))]:
            with self.subTest(slot=slot):
                self.send(replace(ix, slot, item), reject=True)
        # The program must reject every missing SPL write privilege before the first call.
        for slot in (3, 5, 6, 7, 8, 9):
            with self.subTest(read_only=slot):
                self.send(replace(ix, slot, meta(ix.accounts[slot].pubkey)), reject=True, calls=0)
        self.send(ix)
        self.settle(PASS)
        self.seed(gov.SECOND_MARKET, gov.status(gov.market(), FAIL), gov.PROGRAM)
        self.send(replace(v.action(REDEEM), 1, meta(gov.SECOND_MARKET)), reject=True)
        v.check((875, 125, 125), (1000, 0, 0))

    def test_atomic_rollback(self):
        v = self.coin
        self.send(v.initialize())
        self.send(v.action(SPLIT, A, 125), v.action(REDEEM), reject=True, calls=3)
        v.check((1000, 0, 0), (1000, 0, 0))
        self.send(v.action(SPLIT, A, 125))
        self.send(v.transfer(FAIL, A, 50))
        self.send(v.action(MERGE, A, 100), reject=True)
        v.check((875, 125, 75), (1000, 0, 50))
        self.vm.warp_to_slot(gov.END)
        self.send(gov.finalize(), v.action(MERGE, A, 1), reject=True)
        self.send(gov.finalize(), v.action(REDEEM), calls=3)
        v.check((1000, 0, 0), (1000, 0, 50))
        self.send(v.action(REDEEM, B), calls=3)
        v.check((1000, 0, 0), (1000, 0, 0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="?", default=ELF)
    args, remaining = parser.parse_known_args()
    ELF = args.program
    unittest.main(argv=[__file__, *remaining])
