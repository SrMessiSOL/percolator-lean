#!/usr/bin/env python3
"""Signed LiteSVM tests for the standalone spot program. Requires solders==0.29.0.

python3 -B scripts/test_futarchy_spot.py build/futarchy_spot.so -v

LiteSVM starts with funded SPL accounts. The System Program allocates the pool.
All subsequent transfers and fee collections run through the compiled program.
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


ELF = Path(__file__).resolve().parents[1] / "build" / "futarchy_spot.so"
SIZE = 448
PROGRAM, BASE, QUOTE, OTHER = (Pubkey.from_bytes(bytes(range(31)) + bytes([n]))
                               for n in range(4))
SELL, BUY = 1, 2
TOKEN_INVOKE = f"Program {TOKEN} invoke [2]"


def meta(key, flags=""):
    return AccountMeta(key, "s" in flags, "w" in flags)


def replace(ix, index, item):
    accounts = ix.accounts
    accounts[index] = item
    return Instruction(PROGRAM, ix.data, accounts)


class Spot(unittest.TestCase):
    def setUp(self):
        self.vm = LiteSVM()
        self.vm.add_program_from_file(PROGRAM, ELF)
        self.payer, self.pool, self.dao, self.trader = (Keypair() for _ in range(4))
        self.key = self.pool.pubkey()
        self.auth, self.bump = Pubkey.find_program_address([b"FSPT", bytes(self.key)], PROGRAM)
        self.vaults, self.treasuries, self.wallets = (
            [ata(owner, mint) for mint in (BASE, QUOTE)]
            for owner in (self.auth, self.dao.pubkey(), self.trader.pubkey())
        )
        self.assertIsInstance(self.vm.airdrop(self.payer.pubkey(), 100_000_000),
                              TransactionMetadata)
        self.send(create_account(dict(
            from_pubkey=self.payer.pubkey(), to_pubkey=self.key, space=SIZE,
            lamports=self.vm.minimum_balance_for_rent_exemption(SIZE), owner=PROGRAM,
        )))
        self.fund()

    def fund(self, base=2_000_003, quote=1_000_007, wallet=500_000):
        self.reserves, self.fees = [base, quote], [0, 0]
        self.balances, self.paid = [wallet, wallet], [23, 37]
        for i, mint in enumerate((BASE, QUOTE)):
            total = self.reserves[i] + wallet + self.paid[i]
            self.seed(mint, Mint(None, total, 6 + i, True))
            self.token(self.vaults[i], mint, self.auth, self.reserves[i])
            self.token(self.treasuries[i], mint, self.dao.pubkey(), self.paid[i])
            self.token(self.wallets[i], mint, self.trader.pubkey(), wallet)

    def seed(self, address, state):
        self.vm.set_account(address, Account(5_000_000, bytes(state), TOKEN, False, 2**64 - 1))

    def token(self, address, mint, owner, amount, delegate=None):
        self.seed(address, TokenAccount(mint, owner, amount, delegate,
                                       TokenAccountState.Initialized, None, int(delegate is not None)))

    def send(self, *instructions, reject=False, transfers=0):
        keys = {a.pubkey for ix in instructions for a in ix.accounts if a.is_signer}
        signers = [k for k in (self.pool, self.dao, self.trader) if k.pubkey() in keys]
        accounts = {a.pubkey for ix in instructions for a in ix.accounts}
        if reject:
            before = {k: self.vm.get_account(k) for k in accounts}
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
            self.assertEqual({k: self.vm.get_account(k) for k in accounts}, before)
            result = result.meta()
            self.assertIn(f"Program {PROGRAM} invoke [1]", result.logs())
        else:
            self.assertIsInstance(result, TransactionMetadata)
        self.assertEqual(result.logs().count(TOKEN_INVOKE), transfers, result)
        return result.logs()

    def initialize(self, bps):
        return Instruction(PROGRAM, pack("<BQQQ", 0, bps, 0, 0), [
            meta(self.key, "sw"), meta(self.dao.pubkey(), "s"), meta(BASE), meta(QUOTE),
            *(meta(k) for k in (*self.vaults, *self.treasuries, self.auth)),
        ])

    def start(self, bps=37):
        self.bps = bps
        self.send(self.initialize(bps))
        self.check()

    def swap(self, side, gross=10_001, minimum=1):
        i, j = (0, 1) if side == SELL else (1, 0)
        mints = (BASE, QUOTE)
        return Instruction(PROGRAM, pack("<BQQ", side, gross, minimum), [
            meta(self.key, "w"), meta(self.trader.pubkey(), "s"), meta(self.wallets[i], "w"),
            meta(mints[i]), meta(self.vaults[i], "w"), meta(self.vaults[j], "w"),
            meta(mints[j]), meta(self.wallets[j], "w"), meta(self.auth), meta(TOKEN),
        ])

    def sweep(self, i):
        return Instruction(PROGRAM, bytes([3 + i]), [
            meta(self.key, "w"), meta(self.vaults[i], "w"), meta((BASE, QUOTE)[i]),
            meta(self.treasuries[i], "w"), meta(self.auth), meta(TOKEN),
        ])

    def check(self):
        header = pack("<4sB3x5Q", b"FSPT", self.bump, self.bps, *self.reserves, *self.fees)
        keys = (self.dao.pubkey(), BASE, QUOTE, *self.vaults, *self.treasuries)
        pool = self.vm.get_account(self.key)
        self.assertEqual(pool.owner, PROGRAM)
        self.assertEqual(pool.data, header + b"".join(map(bytes, keys)) + bytes(SIZE - 272))
        for i in range(2):
            for key, amount in [(self.vaults[i], self.reserves[i] + self.fees[i]),
                                (self.wallets[i], self.balances[i]),
                                (self.treasuries[i], self.paid[i])]:
                self.assertEqual(TokenAccount.from_bytes(self.vm.get_account(key).data).amount,
                                 amount, key)

    def trade(self, side, gross):
        i, j = (0, 1) if side == SELL else (1, 0)
        x, y = self.reserves[i], self.reserves[j]
        fee = (gross * self.bps + 9_999) // 10_000
        net = gross - fee
        out = net * y // (x + net)
        self.send(self.swap(side, gross, out + 1), reject=True)
        self.send(self.swap(side, gross, out), transfers=2)
        self.reserves[i] += net
        self.reserves[j] -= out
        self.fees[i] += fee
        self.balances[i] -= gross
        self.balances[j] += out
        self.check()
        self.assertGreaterEqual(self.reserves[i] * self.reserves[j], x * y)

    def collect(self, i):
        self.send(self.sweep(i), transfers=1)
        self.paid[i] += self.fees[i]
        self.fees[i] = 0
        self.check()
        self.send(self.sweep(i), reject=True)

    def test_trade_and_collect_by_asset(self):
        self.start()
        self.trade(SELL, 10_001)
        self.trade(BUY, 23_451)
        self.trade(SELL, 20_000)
        self.collect(0)
        self.collect(1)

    def test_zero_fee(self):
        self.start(0)
        self.trade(BUY, 3)
        self.trade(SELL, 10_009)
        for i in range(2):
            self.send(self.sweep(i), reject=True)

    def test_wide_multiplication(self):
        self.fund(base=2**61 + 1, quote=2**62 + 9, wallet=2**60)
        self.start(50)
        self.trade(SELL, 2**58 + 11)
        self.trade(BUY, 2**59 - 1)
        self.collect(1)
        self.collect(0)

    def test_initialization(self):
        ix = self.initialize(37)
        for index, item in [(0, meta(self.key, "w")), (1, meta(self.dao.pubkey())),
                            (3, meta(BASE)), (4, meta(self.wallets[0])),
                            (6, meta(self.wallets[0])), (8, meta(OTHER))]:
            with self.subTest(index=index):
                self.send(replace(ix, index, item), reject=True)
        self.send(self.initialize(10_001), reject=True)
        for key, owner, amount in [(self.vaults[0], self.auth, self.reserves[0]),
                                   (self.treasuries[0], self.dao.pubkey(), self.paid[0])]:
            self.token(key, BASE, owner, amount, delegate=OTHER)
            self.send(ix, reject=True)
            self.token(key, BASE, owner, amount)
        self.fund(base=0)
        self.send(ix, reject=True)
        self.fund()
        self.start()
        self.send(self.initialize(12), reject=True)

    def test_swap_constraints(self):
        self.start()
        ix = self.swap(SELL)
        for index, item in [(1, meta(self.trader.pubkey())), (3, meta(QUOTE)),
                            (4, meta(self.wallets[0], "w")), (5, meta(self.vaults[0], "w")),
                            (7, meta(self.wallets[0], "w")), (8, meta(OTHER)), (9, meta(OTHER))]:
            with self.subTest(index=index):
                self.send(replace(ix, index, item), reject=True)
        for payload in (ix.data[:-1], ix.data + b"\0", b"\xff"):
            self.send(Instruction(PROGRAM, payload, ix.accounts), reject=True)
        for gross in (0, 1, 2):
            self.send(self.swap(SELL, gross, 0), reject=True)

    def test_direct_swap_requires_idle_pool(self):
        self.start()
        # Seed the active flag while the proposal-opening instruction is under development.
        pool = self.vm.get_account(self.key)
        active = pool.data[:5] + b"\x01" + pool.data[6:]
        self.vm.set_account(self.key, Account(pool.lamports, active, pool.owner, False,
                                              pool.rent_epoch))
        for side in (SELL, BUY):
            self.send(self.swap(side), reject=True)

    def test_second_transfer_failure_reverts_input_and_fee(self):
        self.start()
        # The input CPI succeeds. SPL rejects the second transfer to a frozen account.
        self.seed(self.wallets[1], TokenAccount(QUOTE, self.trader.pubkey(), self.balances[1],
                                               None, TokenAccountState.Frozen, None, 0))
        logs = self.send(self.swap(SELL), reject=True, transfers=2)
        self.assertEqual(logs.count(f"Program {TOKEN} success"), 1)
        self.assertIn(f"Program {TOKEN} failed: custom program error: 0x11", logs)
        self.check()

    def test_treasury_binding_and_atomicity(self):
        self.start()
        self.trade(SELL, 31_001)
        sweep = self.sweep(0)
        # Even a second valid DAO account for the same mint is not the nominated recipient.
        self.token(OTHER, BASE, self.dao.pubkey(), 0)
        for destination in (OTHER, self.wallets[0], self.treasuries[1], self.vaults[0]):
            self.send(replace(sweep, 3, meta(destination, "w")), reject=True)
        # The account address stays fixed but its SPL authority changes before collection.
        self.token(self.treasuries[0], BASE, self.trader.pubkey(), self.paid[0])
        self.send(sweep, reject=True)
        self.token(self.treasuries[0], BASE, self.dao.pubkey(), self.paid[0])
        # The first instruction reaches SPL. Failure of the next one reverts all writes.
        self.send(sweep, sweep, reject=True, transfers=1)
        self.send(self.swap(BUY), self.swap(BUY, minimum=2**64 - 1), reject=True, transfers=2)
        self.check()
        self.collect(0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="?", default=ELF)
    args, remaining = parser.parse_known_args()
    ELF = args.program
    unittest.main(argv=[__file__, *remaining])
