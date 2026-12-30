#!/usr/bin/env python3
"""Signed LiteSVM tests of Core fees, auction settlement and protocol-owned spot.

python3 -B scripts/test_fee_auctions.py --build build -v   (solders==0.29.0)

All state comes from signed instructions. FeeAuctions uses SPL starter balances.
FirstEmission obtains its entire COIN supply from the original Incentives ELF.
Amounts are token atoms. Market parameters and thresholds are test inputs.
"""

import argparse
import json
import os
import unittest
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM, create_account
from solders.token import ID as TOKEN
from solders.token.state import Mint, TokenAccount
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata, TransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError


ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
CORE, PROGRAM = Pubkey.new_unique(), Pubkey.new_unique()
INIT, START, BID, SETTLE, CLAIM, ACTIVATE, ABANDON = range(23, 30)
BIND, SELL = 6, 7


def meta(key, flags=""):
    return AccountMeta(key, "s" in flags, "w" in flags)


def replace(ix, index, account):
    accounts = ix.accounts
    accounts[index] = account
    return Instruction(ix.program_id, ix.data, accounts)


class AuctionBank(unittest.TestCase):
    def key(self):
        k = Keypair()
        self.keys[k.pubkey()] = k
        return k.pubkey()

    def send_recorded(self, tx):
        """Optionally replay writable CPI frames in Lean for signed, single-action tests."""
        path = os.environ.get("FUTARCHY_FRAMES")
        if not path:
            return self.vm.send_transaction(tx)
        msg = tx.message
        keys, header = msg.account_keys, msg.header
        actions = [ix for ix in msg.instructions if keys[ix.program_id_index] == PROGRAM
                   and ix.data and ix.data[0] in (3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 24, 25, 26, 27, 28, 29)]
        if not actions:
            return self.vm.send_transaction(tx)
        # A compute-budget instruction can precede the one observed instruction.
        # Never use transaction boundaries as if they were intermediate snapshots.
        from solders.compute_budget import ID as COMPUTE_BUDGET
        self.assertEqual([ix for ix in msg.instructions if keys[ix.program_id_index] != COMPUTE_BUDGET],
                         actions)
        self.assertEqual(len(actions), 1)
        ix = actions[0]
        signed = header.num_required_signatures
        writable = {keys[i] for i in ix.accounts if i < signed - header.num_readonly_signed_accounts
                    or signed <= i < len(keys) - header.num_readonly_unsigned_accounts}

        def snapshot(key):
            a = self.vm.get_account(key)
            if a is None:
                return dict(owner=[0] * 32, data=[], lamports=0)
            return dict(owner=list(bytes(a.owner)), data=list(a.data), lamports=a.lamports)

        before = {k: snapshot(k) for k in writable}
        result = self.vm.send_transaction(tx)
        if isinstance(result, TransactionMetadata):
            pairs = [dict(key=list(bytes(k)), before=old, after=snapshot(k)) for k, old in before.items()]
            with open(path, "a", encoding="utf-8") as out:
                print(json.dumps(dict(pid=list(bytes(PROGRAM)), op=ix.data[0], pairs=pairs),
                                 separators=(",", ":")), file=out)
        return result

    def send(self, ix, *, reject=False):
        signers = {a.pubkey for a in ix.accounts if a.is_signer} | {self.payer}
        if reject:
            touched = {a.pubkey for a in ix.accounts} - {self.payer}
            before = {k: self.vm.get_account(k) for k in touched}
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer([ix], self.payer, [self.keys[k] for k in signers],
                                               self.vm.latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), 1232)
        result = self.send_recorded(tx)
        if reject:
            self.assertIsInstance(result, FailedTransactionMetadata)
            self.assertIsInstance(result.err(), TransactionErrorInstructionError)
            self.assertNotIn(result.err().err, (Error.ProgramFailedToComplete,
                                                Error.ComputationalBudgetExceeded), result)
            self.assertIn(f"Program {ix.program_id} invoke [1]", result.meta().logs())
            self.assertEqual({k: self.vm.get_account(k) for k in touched}, before)
        else:
            self.assertIsInstance(result, TransactionMetadata)

    def create(self, size, owner=PROGRAM, *, key=None):
        key = key or self.key()
        self.send(create_account(dict(from_pubkey=self.payer, to_pubkey=key, space=size,
                                      lamports=self.vm.minimum_balance_for_rent_exemption(size),
                                      owner=owner)))
        return key

    def mint(self, authority=None):
        key = self.create(82, TOKEN)
        self.send(Instruction(TOKEN, bytes([20, 6]) + bytes(authority or self.dao) + bytes([0]),
                              [meta(key, "w")]))
        return key

    def wallet(self, mint, owner, amount=0):
        key = self.create(165, TOKEN)
        self.send(Instruction(TOKEN, bytes([18]) + bytes(owner), [meta(key, "w"), meta(mint)]))
        if amount:
            self.send(Instruction(TOKEN, pack("<BQ", 7, amount),
                                  [meta(mint, "w"), meta(key, "w"), meta(self.dao, "s")]))
        return key

    def data(self, key):
        return self.vm.get_account(key).data

    def word(self, key, offset):
        return unpack_from("<Q", self.data(key), offset)[0]

    def balance(self, account):
        return TokenAccount.from_bytes(self.data(account)).amount

    def supply(self):
        return Mint.from_bytes(self.data(self.coin)).supply

    def balances(self, *accounts):
        return tuple(self.balance(k) for k in accounts)

    def load_pinned(self, program, filename):
        manifest = json.loads((ROOT / "programs.json").read_text(encoding="utf-8"))
        expected = next(row for row in manifest if row["file"] == filename)
        binary = (BUILD / expected["file"]).read_bytes()
        self.assertEqual(sha256(binary).hexdigest(), expected["sha256"])
        self.vm.add_program(program, binary)

    def setup_market(self, initial_coin, insurance_program=None):
        self.vm, self.keys = LiteSVM(), {}
        self.payer, self.dao, self.alice, self.bob = [self.key() for _ in range(4)]
        self.assertIsInstance(self.vm.airdrop(self.payer, 1_000_000_000), TransactionMetadata)
        self.load_pinned(CORE, "percolator.so")
        self.vm.add_program_from_file(PROGRAM, BUILD / "futarchy.so")
        self.coin, self.quote = self.mint(), self.mint()
        self.cfg, self.pool = self.create(392), self.create(736)
        self.reward = Pubkey.find_program_address([b"rewm", bytes(self.cfg)], PROGRAM)[0]
        self.lp = Pubkey.find_program_address([b"FSPT", bytes(self.pool)], PROGRAM)[0]
        self.dex, self.market = self.create(80, CORE), self.create(456, CORE)
        self.vault = Pubkey.find_program_address([b"dvlt", bytes(self.dex)], CORE)[0]
        self.send(Instruction(CORE, bytes(2), [
            meta(self.dex, "sw"), meta(self.payer, "sw"), meta(self.quote), meta(self.vault, "w"),
            meta(TOKEN), meta(SYSTEM)]))
        terms = pack("<B10Q", 2, 1000, 500, 50, 20, 75, 10**12, 50, 1, 0, 10_000)
        self.insurance = self.key() if insurance_program is None else Pubkey.find_program_address(
            [b"insp", bytes(self.market), bytes(8), bytes(8)], insurance_program)[0]
        self.buffer = self.key() if insurance_program is None else Pubkey.find_program_address(
            [b"bufp", bytes(self.market), bytes(8), bytes(8)], insurance_program)[0]
        terms += bytes(self.reward) + bytes(self.insurance) + bytes(self.buffer) + bytes(self.payer)
        self.send(Instruction(CORE, terms, [
            meta(self.dex, "w"), meta(self.market, "sw"), meta(self.quote), meta(self.payer)]))
        self.assertEqual(self.data(self.market)[80:112], bytes(self.reward))

        self.cash, self.escrow = self.wallet(self.quote, self.reward), self.wallet(self.coin, self.reward)
        self.send(Instruction(PROGRAM, pack("<B4Q", INIT, 32, 100, 1_000_000, 1), [
            meta(self.cfg, "sw"), meta(CORE), meta(self.dex), meta(self.market), meta(self.reward),
            meta(self.quote), meta(self.cash), meta(self.coin), meta(self.escrow), meta(TOKEN)]))
        self.assertEqual(self.data(self.cfg)[:4], b"REWM")
        self.assertEqual(self.data(self.cfg)[336:], bytes(56))
        self.base_lp, self.quote_lp = self.wallet(self.coin, self.lp), self.wallet(self.quote, self.lp)
        self.base_fees, self.quote_fees = self.wallet(self.coin, self.dao), self.wallet(self.quote, self.dao)
        self.source = self.wallet(self.coin, self.alice, initial_coin)
        self.dest = self.wallet(self.quote, self.alice)

    def accrue(self, quantity=2_500_000, *, transfer_leg=False, reprice=False):
        """A round trip with 20 bps per opening trader, optionally with accrued PnL."""
        before = self.word(self.market, 400)
        owners = [self.key() for _ in range(3 if transfer_leg else 2)]
        portfolios = []
        for owner in owners:
            portfolio = self.create(136 + 8 * 96, CORE)
            portfolios.append(portfolio)
            wallet = self.wallet(self.quote, owner, 100_000_000)
            self.send(Instruction(CORE, bytes([5]), [
                meta(self.dex), meta(portfolio, "sw"), meta(owner, "s")]))
            self.send(Instruction(CORE, pack("<BQ", 6, 100_000_000), [
                meta(self.dex), meta(portfolio, "w"), meta(owner, "s"), meta(wallet, "w"),
                meta(self.quote), meta(self.vault, "w"), meta(TOKEN)]))
        self.vm.warp_to_slot(self.vm.get_clock().slot + 2)
        self.send(Instruction(CORE, pack("<BQ", 4, 1_000_000), [meta(self.market, "w"), meta(self.payer, "s")]))
        # With a transfer, a third trader opens the long before flattening with the short.
        trades = [(0, 1), (2, 0), (1, 2)] if transfer_leg else [(0, 1), (1, 0)]
        for pair in trades:
            if reprice and pair == (2, 0):
                self.vm.warp_to_slot(self.vm.get_clock().slot + 2)
                self.send(Instruction(CORE, pack("<BQ", 4, 1_001_000), [
                    meta(self.market, "w"), meta(self.payer, "s")]))
            self.send(Instruction(CORE, pack("<BBBQQ", 11, 0, 0, quantity, 0), [
                meta(self.dex), *(meta(portfolios[i], "w") for i in pair),
                *(meta(owners[i], "s") for i in pair), meta(self.market, "w")]))
        self.assertEqual(self.word(self.market, 352), 0)
        if not reprice:
            fee = (quantity * 20 + 9999) // 10_000
            self.assertEqual(self.word(self.market, 400) - before, len(owners) * fee)
        return portfolios[0]

    def bind_ix(self, goal):
        return Instruction(PROGRAM, pack("<B4Q", BIND, 37, 1, 1, goal), [
            meta(self.pool, "sw"), meta(self.dao, "s"), meta(self.coin), meta(self.quote),
            meta(self.base_lp), meta(self.quote_lp), meta(self.base_fees), meta(self.quote_fees),
            meta(self.lp), meta(self.cfg, "sw")])

    def bind(self, goal):
        self.send(self.bind_ix(goal))
        self.assertEqual(self.data(self.pool)[:4], b"FUND")
        self.assertEqual(self.data(self.cfg)[336:], pack("<3Q", goal, 0, 0) + bytes(self.pool))

    def start_ix(self):
        return Instruction(PROGRAM, bytes([START]), [
            meta(self.cfg, "w"), meta(self.create(96), "sw"), meta(self.dex, "w"), meta(self.market, "w"),
            meta(self.reward), meta(self.quote), meta(self.vault, "w"), meta(self.cash, "w"),
            meta(TOKEN), meta(CORE)])

    def start(self, expected_pot):
        ix = self.start_ix()
        self.epoch = ix.accounts[1].pubkey
        fees = self.word(self.market, 400)
        reserves = self.data(self.market)[360:400]
        vault, cash = self.balances(self.vault, self.cash)
        self.send(ix)
        self.assertEqual(self.balances(self.vault, self.cash), (vault - fees, cash + fees))
        self.assertEqual(self.data(self.market)[360:400], reserves)
        self.assertEqual(self.word(self.market, 400), 0)
        self.assertEqual(self.data(self.cfg)[232:264], bytes(self.epoch))
        self.assertEqual(self.word(self.epoch, 48), expected_pot)
        self.assertEqual(self.word(self.cfg, 296), expected_pot)

    def bid(self, amount, owner=None, source=None):
        receipt = self.create(120)
        self.send(Instruction(PROGRAM, pack("<BQ", BID, amount), [
            meta(self.cfg), meta(self.epoch, "w"), meta(receipt, "sw"), meta(owner or self.alice, "s"),
            meta(source or self.source, "w"), meta(self.escrow, "w"), meta(TOKEN)]))
        return receipt

    def settle(self, *, paid, rollover, matched, coin, burn=0):
        self.vm.warp_to_slot(self.word(self.epoch, 88))
        supply, escrow, pending = self.supply(), self.balance(self.escrow), self.word(self.cfg, 312)
        ix = Instruction(PROGRAM, bytes([SETTLE]), [
            meta(self.cfg, "w"), meta(self.epoch, "w"), meta(self.reward),
            meta(self.escrow, "w"), meta(self.coin, "w"), meta(TOKEN)])
        self.send(ix)
        self.assertEqual(self.data(self.epoch)[4], 1)
        self.assertEqual(self.word(self.epoch, 72), paid)
        self.assertEqual(unpack_from("<3Q", self.data(self.cfg), 296), (0, rollover, pending + paid))
        self.assertEqual(unpack_from("<2Q", self.data(self.cfg), 344), (matched, coin))
        self.assertEqual((self.supply(), self.balance(self.escrow)), (supply - burn, escrow - burn))
        self.send(ix, reject=True)

    def claim(self, receipt, expected, owner=None, dest=None):
        dest = dest or self.dest
        before, cash = self.balances(dest, self.cash)
        epoch = Pubkey.from_bytes(self.data(receipt)[40:72])
        self.send(Instruction(PROGRAM, bytes([CLAIM]), [
            meta(self.cfg, "w"), meta(epoch), meta(receipt, "w"), meta(owner or self.alice, "sw"),
            meta(self.reward), meta(self.cash, "w"), meta(dest, "w"), meta(self.quote), meta(TOKEN)]))
        self.assertEqual(self.balances(dest, self.cash), (before + expected, cash - expected))
        self.assertEqual(self.vm.get_balance(receipt) or 0, 0)

    def resolve(self):
        # Stale oracle, no open legs. Core still owes fees until Reward collects them.
        self.vm.warp_to_slot(self.word(self.market, 288) + self.word(self.market, 264) + 1)
        for op in (14, 16):
            self.send(Instruction(CORE, bytes([op]), [meta(self.market, "w")]))
        self.assertEqual(self.data(self.market)[4], 2)
        self.close_ix = Instruction(CORE, bytes([26]), [meta(self.market, "w"), meta(self.payer, "w")])
        if self.word(self.market, 400):
            self.send(self.close_ix, reject=True)

    def abandon_ix(self):
        return Instruction(PROGRAM, bytes([ABANDON]), [
            meta(self.cfg, "w"), meta(self.escrow, "w"), meta(self.dex), meta(self.market),
            meta(self.reward), meta(self.coin, "w"), meta(self.pool, "w"), meta(self.cash),
            meta(TOKEN), meta(CORE)])

    def activate_ix(self):
        return Instruction(PROGRAM, bytes([ACTIVATE]), [
            meta(self.cfg), meta(self.pool, "w"), meta(self.reward), meta(self.escrow, "w"),
            meta(self.cash, "w"), meta(self.base_lp, "w"), meta(self.quote_lp, "w"), meta(TOKEN)])

    def sell_ix(self):
        return Instruction(PROGRAM, pack("<BQQ", SELL, 1000, 1), [
            meta(self.pool, "w"), meta(self.alice, "s"), meta(self.source, "w"), meta(self.coin),
            meta(self.base_lp, "w"), meta(self.quote_lp, "w"), meta(self.quote), meta(self.dest, "w"),
            meta(self.lp), meta(TOKEN)])


class FeeAuctions(AuctionBank):
    def setUp(self):
        self.setup_market(1_000_000)

    def test_two_prices_then_burn_and_delayed_claims(self):
        self.bind(6000)
        self.accrue()
        self.start(5000)
        first = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.activate_ix(), reject=True)
        self.send(self.sell_ix(), reject=True)

        # 7,000 new fees + 5,000 rollover. The entire last round goes to LP.
        self.accrue(1_750_000)
        self.start(6000)
        second = self.bid(12000)
        self.settle(paid=4000, rollover=4000, matched=6500, coin=17000)
        self.assertEqual(self.balances(self.cash, self.escrow), (17000, 17000))

        # The target is met even before activation. All future auctions burn.
        self.accrue(500_000)
        self.start(6000)
        third = self.bid(12000)
        self.settle(paid=3000, rollover=3000, matched=6500, coin=17000, burn=12000)
        self.assertEqual(self.balances(self.cash, self.escrow), (19000, 17000))
        activate = self.activate_ix()
        self.send(replace(activate, 5, meta(self.source, "w")), reject=True)
        self.send(replace(activate, 6, meta(self.dest, "w")), reject=True)
        self.send(activate)
        self.assertEqual(self.data(self.pool)[:4], b"FSPT")
        self.assertEqual(self.balances(self.base_lp, self.quote_lp, self.escrow, self.cash),
                         (17000, 6500, 0, 12500))
        self.assertEqual(unpack_from("<2Q", self.data(self.pool), 16), (17000, 6500))
        self.send(activate, reject=True)
        self.claim(second, 4000)
        self.claim(first, 2500)
        self.claim(third, 3000)
        self.assertEqual((self.word(self.cfg, 312), self.balance(self.cash)), (0, 3000))

        # Spot now trades at the pooled reserve ratio, with the configured fee.
        before = self.balance(self.dest)
        self.send(self.sell_ix())
        out = 996 * 6500 // (17000 + 996)
        self.assertEqual(self.balance(self.dest), before + out)
        self.assertEqual(unpack_from("<4Q", self.data(self.pool), 16), (17996, 6500 - out, 4, 0))

        source, dest = self.balances(self.source, self.dest)
        self.send(Instruction(PROGRAM, pack("<BQQ", 8, 1000, 1), [
            meta(self.pool, "w"), meta(self.alice, "s"), meta(self.dest, "w"), meta(self.quote),
            meta(self.quote_lp, "w"), meta(self.base_lp, "w"), meta(self.coin), meta(self.source, "w"),
            meta(self.lp), meta(TOKEN)]))
        bought = 996 * 17996 // (6500 - out + 996)
        self.assertEqual(self.balances(self.source, self.dest), (source + bought, dest - 1000))
        reserves = (17996 - bought, 6500 - out + 996)
        self.assertEqual(unpack_from("<4Q", self.data(self.pool), 16), (*reserves, 4, 4))
        for op, vault, mint, fees in ((9, self.base_lp, self.coin, self.base_fees),
                                      (10, self.quote_lp, self.quote, self.quote_fees)):
            sweep = Instruction(PROGRAM, bytes([op]), [
                meta(self.pool, "w"), meta(vault, "w"), meta(mint), meta(fees, "w"),
                meta(self.lp), meta(TOKEN)])
            self.send(sweep)
            self.assertEqual(self.balance(fees), 4)
            self.send(sweep, reject=True)
        self.assertEqual(self.balances(self.base_lp, self.quote_lp), reserves)
        self.assertEqual(unpack_from("<4Q", self.data(self.pool), 16), (*reserves, 0, 0))

    def test_empty_round_exact_threshold_and_donation(self):
        self.accrue()
        self.send(self.start_ix(), reject=True)
        self.send(self.bind_ix(0), reject=True)
        self.send(replace(self.bind_ix(2500), 9, meta(self.cfg, "w")), reject=True)
        self.bind(2500)
        self.send(self.bind_ix(3000), reject=True)
        self.start(5000)
        self.settle(paid=0, rollover=10000, matched=0, coin=0)
        self.send(self.activate_ix(), reject=True)
        self.start(5000)
        self.assertEqual(self.word(self.epoch, 56), 2500)
        alice_bid = self.bid(1000)
        bob_bid = self.bid(1500, self.bob, self.wallet(self.coin, self.bob, 1500))
        self.settle(paid=2500, rollover=5000, matched=2500, coin=2500)
        self.claim(bob_bid, 1500, self.bob, self.wallet(self.quote, self.bob))
        self.send(Instruction(TOKEN, pack("<BQ", 3, 99), [
            meta(self.source, "w"), meta(self.base_lp, "w"), meta(self.alice, "s")]))
        # The first burn epoch already has bids. The LP must not take either
        # the new bid or Alice's unclaimed payment from the previous epoch.
        self.start(5000)
        self.assertEqual(self.word(self.epoch, 56), 2500)
        next_bid = self.bid(2500)
        self.send(self.activate_ix())
        self.assertEqual(self.balances(self.base_lp, self.quote_lp), (2599, 2500))
        self.assertEqual(unpack_from("<2Q", self.data(self.pool), 16), (2500, 2500))
        self.assertEqual(self.balances(self.escrow, self.cash), (2500, 6000))
        self.claim(alice_bid, 1000)
        self.settle(paid=2500, rollover=2500, matched=2500, coin=2500, burn=2500)
        self.claim(next_bid, 2500)
        self.assertEqual((self.word(self.cfg, 312), self.balance(self.cash)), (0, 2500))
        self.assertEqual(self.balances(self.base_lp, self.quote_lp), (2599, 2500))


class ClosedAuctions(AuctionBank):
    def setUp(self):
        self.setup_market(1_000_000)

    def start_from_carry(self, pot):
        # Reward still requires the original market address after Core closes.
        self.assertEqual(self.vm.get_balance(self.market) or 0, 0)
        before = self.balances(self.vault, self.cash)
        carry = self.word(self.cfg, 304)
        ix = self.start_ix()
        self.epoch = ix.accounts[1].pubkey
        self.send(ix)
        self.assertEqual(self.vm.get_balance(self.market) or 0, 0)
        self.assertEqual(self.balances(self.vault, self.cash), before)
        self.assertEqual(self.word(self.epoch, 48), pot)
        self.assertEqual(unpack_from("<2Q", self.data(self.cfg), 296), (pot, carry - pot))

    def test_closed_market_carry_can_finish_pool_and_burn(self):
        self.bind(3600)
        self.accrue()
        self.resolve()
        self.send(self.abandon_ix(), reject=True)
        self.start(5000)
        first = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.activate_ix(), reject=True)
        self.send(self.close_ix)
        self.send(self.abandon_ix(), reject=True)
        self.start_from_carry(2500)
        second = self.bid(2500)
        self.settle(paid=1250, rollover=2500, matched=3750, coin=7500)
        self.send(self.abandon_ix(), reject=True)
        self.send(self.activate_ix())
        self.assertEqual(self.balances(self.base_lp, self.quote_lp, self.cash), (7500, 3750, 6250))
        self.start_from_carry(2500)
        third = self.bid(2500)
        self.settle(paid=1250, rollover=1250, matched=3750, coin=7500, burn=2500)
        self.claim(second, 1250)
        self.claim(first, 2500)
        self.claim(third, 1250)
        self.assertEqual(self.balances(self.cash, self.escrow), (1250, 0))
        self.assertEqual(self.word(self.cfg, 312), 0)

    def test_resolution_waits_for_positive_pnl(self):
        self.bind(8000)
        winner = self.accrue(transfer_leg=True, reprice=True)
        self.resolve()
        self.assertEqual((self.word(self.market, 376), self.word(self.market, 400)), (2500, 15_005))
        self.send(self.abandon_ix(), reject=True)
        self.send(Instruction(CORE, bytes([17, 0]), [meta(self.market, "w"), meta(winner, "w")]))
        self.assertEqual(self.word(self.market, 376), 0)
        self.send(self.abandon_ix())
        self.start(15_005)
        self.send(self.close_ix)

    def test_no_fees_or_inventory_cannot_start_empty_buyback(self):
        self.bind(1)
        self.resolve()
        self.send(self.close_ix)
        self.send(self.abandon_ix())
        self.assertEqual(self.data(self.pool)[:4], b"VOID")
        self.send(self.start_ix(), reject=True)
        self.send(self.abandon_ix(), reject=True)
        self.assertEqual(self.balances(self.cash, self.escrow), (0, 0))

    def test_odd_final_fees_without_inventory(self):
        self.bind(2)
        self.accrue(500, transfer_leg=True)
        self.assertEqual(self.word(self.market, 400), 3)
        self.send(self.abandon_ix(), reject=True)
        self.resolve()
        self.send(self.start_ix(), reject=True)
        supply = self.supply()
        self.send(self.abandon_ix())
        self.assertEqual(self.supply(), supply)
        self.assertEqual(self.word(self.market, 400), 3)
        self.assertEqual(self.word(self.cfg, 304), 0)
        self.start(3)
        self.assertEqual(self.word(self.epoch, 56), 0)
        bid = self.bid(1)
        self.send(self.close_ix)
        self.settle(paid=3, rollover=0, matched=0, coin=0, burn=1)
        self.claim(bid, 3)
        self.assertEqual(self.balances(self.cash, self.escrow), (0, 0))

    def test_shortfall_preserves_claims_and_burns_only_recorded_inventory(self):
        self.bind(6000)
        self.accrue()
        self.start(5000)
        first = self.bid(5000)
        self.resolve()
        self.send(self.abandon_ix(), reject=True)
        self.send(self.close_ix)
        self.send(self.abandon_ix(), reject=True)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.start_ix(), reject=True)
        self.send(Instruction(TOKEN, pack("<BQ", 3, 99), [
            meta(self.source, "w"), meta(self.escrow, "w"), meta(self.alice, "s")]))
        supply = self.supply()
        ix = self.abandon_ix()
        for pos, other in [(1, self.source), (2, self.coin), (3, self.key()), (4, self.alice),
                           (5, self.quote), (6, self.cfg), (7, self.dest), (8, SYSTEM), (9, PROGRAM)]:
            self.send(replace(ix, pos, meta(other, "w" if ix.accounts[pos].is_writable else "")), reject=True)
        self.send(ix)
        self.assertEqual(self.data(self.cfg)[6], 1)
        self.assertEqual(self.data(self.pool)[:4], b"VOID")
        self.assertEqual(self.supply(), supply - 5000)
        self.assertEqual(self.balances(self.cash, self.escrow, self.quote_lp, self.base_lp), (10_000, 99, 0, 0))
        self.assertEqual(unpack_from("<3Q", self.data(self.cfg), 296), (0, 7500, 2500))
        self.assertEqual(unpack_from("<3Q", self.data(self.cfg), 336), (6000, 0, 0))
        for illegal in (ix, self.activate_ix(), self.sell_ix(), self.bind_ix(1)):
            self.send(illegal, reject=True)
        self.start_from_carry(7500)
        second = self.bid(7500)
        self.settle(paid=3750, rollover=3750, matched=0, coin=0, burn=7500)
        self.claim(second, 3750)
        self.claim(first, 2500)
        self.assertEqual(self.word(self.cfg, 312), 0)
        self.assertEqual(self.balances(self.cash, self.escrow), (3750, 99))

    def final_capacity(self, goal):
        self.bind(goal)
        self.accrue()
        self.start(5000)
        first = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.abandon_ix(), reject=True)
        self.accrue(500_000)
        self.resolve()
        self.assertEqual(self.word(self.market, 400), 2000)
        return first

    def test_capacity_includes_final_core_fees_at_equality(self):
        self.final_capacity(6000)
        self.send(self.abandon_ix(), reject=True)
        self.start(3500)

    def test_one_atom_short_releases_match_and_collects_final_fees_once(self):
        first = self.final_capacity(6001)
        self.send(self.start_ix(), reject=True)
        supply = self.supply()
        self.send(self.abandon_ix())
        self.assertEqual(self.supply(), supply - 5000)
        self.assertEqual(self.word(self.cfg, 304), 7500)
        self.assertEqual(self.word(self.market, 400), 2000)
        self.start(9500)
        self.send(self.close_ix)
        second = self.bid(9500)
        self.settle(paid=4750, rollover=4750, matched=0, coin=0, burn=9500)
        self.claim(first, 2500)
        self.claim(second, 4750)
        self.assertEqual(self.balances(self.cash, self.escrow), (4750, 0))


class FirstEmission(AuctionBank):
    def setUp(self):
        self.ins, self.inc = Pubkey.new_unique(), Pubkey.new_unique()
        self.setup_market(0, insurance_program=self.ins)
        self.load_pinned(self.ins, "insurance_module.so")
        self.load_pinned(self.inc, "incentives_module.so")

    def insurance_receipt(self):
        self.send(Instruction(self.ins, pack("<B2Q", 0, 0, 0), [
            meta(self.insurance, "w"), meta(self.payer, "sw"), meta(self.market), meta(self.dex),
            meta(self.quote), meta(CORE), meta(SYSTEM)]))
        receipt = self.create(128, self.ins)
        funds = self.wallet(self.quote, self.alice, 100_000)
        self.send(Instruction(self.ins, pack("<B2Q", 1, 100_000, 1), [
            meta(self.insurance, "w"), meta(receipt, "sw"), meta(self.alice, "s"),
            meta(self.dex, "w"), meta(self.market, "w"), meta(funds, "w"), meta(self.quote),
            meta(self.vault, "w"), meta(TOKEN), meta(CORE)]))
        self.assertEqual(self.data(receipt)[:4], b"INSR")
        self.assertEqual(self.word(receipt, 8), 99_000)
        self.assertEqual(self.word(self.market, 368), 100_000)
        return receipt

    def first_claim(self, receipt, *, rate=10_000, weight=10_000, limit=1, delay=4):
        def address(tag, *seeds):
            return Pubkey.find_program_address([tag, *map(bytes, seeds)], self.inc)[0]

        cfg = self.create(208, self.inc)
        auth = address(b"incm", cfg)
        self.send(Instruction(TOKEN, bytes([6, 0, 1]) + bytes(auth),
                              [meta(self.coin, "w"), meta(self.dao, "s")]))
        self.assertEqual(Mint.from_bytes(self.data(self.coin)).mint_authority, auth)
        # The first insurance target receives 10k atoms per epoch in these fixtures.
        schedule = pack("<B6Q", 0, rate, 0, rate, 32, delay, limit)
        self.send(Instruction(self.inc, schedule + bytes(PROGRAM) + bytes(self.dao),
                              [meta(cfg, "sw"), meta(self.coin), meta(auth)]))
        target = address(b"inct", cfg, self.insurance)
        self.send(Instruction(self.inc, pack("<BB32sQB", 5, 1, bytes(self.ins), weight, 1), [
            meta(cfg, "sw"), meta(target, "w"), meta(self.payer, "sw"), meta(SYSTEM), meta(self.insurance)]))
        start = self.word(cfg, 136)
        epoch = address(b"incp", target, bytes(8))
        self.send(Instruction(self.inc, pack("<BQ", 1, 0), [
            meta(cfg, "w"), meta(target, "w"), meta(epoch, "w"), meta(self.payer, "sw"), meta(SYSTEM)]))
        chk = address(b"incc", cfg, receipt)
        self.assertIsInstance(self.vm.airdrop(self.alice, 10_000_000), TransactionMetadata)
        self.send(Instruction(self.inc, bytes([13]), [
            meta(cfg), meta(target), meta(chk, "w"), meta(receipt), meta(self.alice, "sw"), meta(SYSTEM)]))
        self.vm.warp_to_slot(start + 32)
        self.send(Instruction(self.inc, bytes([2, 0]), [
            meta(cfg), meta(target), meta(epoch, "w"), meta(chk, "w"), meta(receipt), meta(self.alice, "s")]))
        self.assertEqual(self.word(epoch, 56), 99_000)
        claim = Instruction(self.inc, bytes([3]), [
            meta(cfg), meta(epoch, "w"), meta(chk, "w"), meta(self.alice, "s"), meta(self.coin, "w"),
            meta(self.source, "w"), meta(auth), meta(TOKEN)])
        self.send(claim, reject=True)
        self.assertEqual(self.supply(), 0)
        self.vm.warp_to_slot(start + 48)
        self.send(claim)
        self.assertEqual((self.supply(), self.balance(self.source)), (10_000, 10_000))
        return cfg, target

    def test_shortfall_does_not_need_or_release_insurance(self):
        self.bind(6000)
        receipt = self.insurance_receipt()
        self.first_claim(receipt)
        self.accrue()
        self.start(5000)
        first = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.resolve()
        self.assertEqual(self.word(self.market, 400), 0)
        self.assertEqual(self.word(self.market, 368), 100_000)
        protected = (self.market, self.insurance, receipt, self.vault)
        before = tuple(map(self.data, protected))
        self.send(self.close_ix, reject=True)
        self.send(self.abandon_ix())
        self.assertEqual(self.supply(), 5000)
        self.start(7500)
        second = self.bid(5000)
        self.settle(paid=3000, rollover=4500, matched=0, coin=0, burn=5000)
        self.claim(second, 3000)
        self.claim(first, 2500)
        self.assertEqual(self.supply(), 0)
        self.assertEqual(self.balance(self.cash), 4500)
        self.assertEqual(tuple(map(self.data, protected)), before)
        self.send(self.close_ix, reject=True)

    def test_first_coin_to_protocol_pool(self):
        self.assertEqual(self.supply(), 0)
        self.bind(2500)
        receipt = self.insurance_receipt()
        self.first_claim(receipt)
        self.accrue()
        self.start(5000)
        bid = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.activate_ix())
        self.claim(bid, 2500)
        self.assertEqual(self.balances(self.source, self.base_lp, self.escrow), (5000, 5000, 0))
        self.assertEqual(self.balances(self.dest, self.quote_lp, self.cash), (2500, 2500, 5000))
        self.assertEqual((self.supply(), self.word(self.market, 368), self.word(receipt, 8)),
                         (10_000, 100_000, 99_000))
        self.assertEqual(self.data(self.pool)[:4], b"FSPT")
        self.assertEqual(unpack_from("<2Q", self.data(self.pool), 16), (5000, 2500))

    def test_auction_pool_opens_conditional_markets(self):
        self.create(88, key=self.dao)
        self.bind(2500)
        self.first_claim(self.insurance_receipt())
        self.accrue()
        self.start(5000)
        bid = self.bid(5000)
        self.settle(paid=2500, rollover=5000, matched=2500, coin=5000)
        self.send(self.activate_ix())
        self.claim(bid, 2500)

        # Open a realm on the same COIN mint and take the proposal's supply snapshot.
        auth = Pubkey.find_program_address([b"govv", bytes(self.dao)], PROGRAM)[0]
        vault = self.wallet(self.coin, auth)
        period = 80
        self.send(Instruction(PROGRAM, pack("<BQ", 20, period), [
            meta(self.dao, "sw"), meta(self.coin), meta(vault), meta(auth)]))
        proposal = self.create(144)
        opened = self.vm.get_clock().slot
        self.send(Instruction(PROGRAM, pack("<BBBQ", 21, 1, 1, 42) + bytes(64), [
            meta(self.dao, "w"), meta(proposal, "sw"), meta(self.coin)]))
        self.assertEqual(self.word(proposal, 128), 10_000)

        # Use the auction-funded pool's quote/base ratio as the initial observation.
        base, quote = unpack_from("<2Q", self.data(self.pool), 16)
        initial = quote * 10**12 // base
        self.send(Instruction(PROGRAM, pack("<B6Q", 16, 10, 12, initial, 0, initial // 40, 0), [
            meta(self.pool, "w"), meta(self.dao, "s")]))
        decision = Pubkey.find_program_address([b"FDEC", bytes(proposal)], PROGRAM)[0]
        self.send(Instruction(PROGRAM, bytes([17]), [
            meta(decision, "w"), meta(self.payer, "sw"), meta(proposal), meta(self.pool), meta(SYSTEM)]))
        records, wallets = [], []
        for mint in (self.coin, self.quote):
            record = self.create(176)
            auth = Pubkey.find_program_address([b"FCLM", bytes(record)], PROGRAM)[0]
            escrow = self.wallet(mint, auth)
            yes, no = self.mint(auth), self.mint(auth)
            self.send(Instruction(PROGRAM, bytes([2]), [
                meta(record, "sw"), meta(decision), meta(mint), meta(escrow), meta(yes), meta(no), meta(auth)]))
            records.append(record)
            wallets.extend([self.wallet(yes, self.lp), self.wallet(no, self.lp)])

        custody = [meta(k) for k in (self.base_lp, self.quote_lp, *wallets)]
        launch = Instruction(PROGRAM, bytes([11]), [
            meta(self.pool, "w"), meta(decision), meta(proposal), *map(meta, records), *custody])
        self.send(launch)
        pool = self.data(self.pool)
        self.assertEqual(pool[5], 1)
        self.assertEqual(pool[272:368], b"".join(map(bytes, [decision, *records])))
        # Spot keeps half. PASS and FAIL are alternative outcomes backed by the other half.
        for offset in (16, 368, 400):
            self.assertEqual(unpack_from("<4Q", pool, offset), (2500, 1250, 0, 0))
        self.assertEqual(self.balances(self.base_lp, self.quote_lp, *wallets), (5000, 2500, 0, 0, 0, 0))
        self.send(launch, reject=True)

        # With no trades the TWAPs tie, so FAIL wins and the whole LP returns to spot.
        self.vm.warp_to_slot(opened + 45)
        self.send(Instruction(PROGRAM, bytes([18]), [meta(self.pool, "w"), meta(decision)]))
        self.vm.warp_to_slot(opened + period)
        self.send(Instruction(PROGRAM, bytes([19]), [meta(self.pool), meta(decision, "w")]))
        self.assertEqual(self.data(decision)[5], 0)  # No liquidity gap.
        self.assertEqual(unpack_from("<5Q", self.data(decision), 88), (initial, initial, opened + period, 0, 0))
        self.send(Instruction(PROGRAM, bytes([0]), [meta(proposal, "w"), meta(decision, "w")]))
        self.assertEqual(self.data(decision)[4], 2)
        self.send(Instruction(PROGRAM, bytes([12]), [meta(self.pool, "w"), meta(decision), *custody]))
        self.assertEqual(self.data(self.pool)[5], 0)
        self.assertEqual(unpack_from("<4Q", self.data(self.pool), 16), (5000, 2500, 0, 0))
        self.assertEqual(self.balances(self.base_lp, self.quote_lp), (5000, 2500))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
