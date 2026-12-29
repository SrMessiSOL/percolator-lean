"""Signed LiteSVM calls to the pinned Reward program, bidding COIN for Core fees.

Set Core's reward recipient to Auction.authority before initialize(). The caller
chooses the auction terms and advances the clock. All amounts are token atoms,
and rates are target atoms per quote atom scaled by 1,000,000.
"""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack

from solders.instruction import Instruction
from solders.pubkey import Pubkey
from solders.token import ID as TOKEN
from solders.token.state import Mint
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorFieldless as Error
from solders.transaction_status import TransactionErrorInstructionError

if __package__:
    from .genesis_insurance import gov, meta, word
else:
    from genesis_insurance import gov, meta, word


class Auction:
    def __init__(self, t, build):
        manifest = json.loads((gov.ROOT / "programs.json").read_text(encoding="utf-8"))
        pinned = next(p for p in manifest if p["entry"] == "Percolator.Reward.Handlers.dispatch")
        binary = (Path(build) / pinned["file"]).read_bytes()
        t.assertEqual(len(binary), pinned["size"], pinned["file"])
        t.assertEqual(sha256(binary).hexdigest(), pinned["sha256"], pinned["file"])
        self.t, self.program = t, Pubkey.new_unique()
        t.vm.add_program(self.program, binary)
        self.cfg = t.create(336, self.program)
        self.authority, self.bump = Pubkey.find_program_address([b"rewm", bytes(self.cfg)], self.program)

    def initialize(self, bank, coin, *, epoch_slots, min_batch, rate, min_rate):
        t = self.t
        self.bank, self.coin = bank, coin
        self.quote_vault = t.wallet(bank.quote, self.authority)
        self.escrow = t.wallet(coin, self.authority)
        terms = pack("<4Q", epoch_slots, min_batch, rate, min_rate)
        t.send(Instruction(self.program, bytes([0]) + terms, [
            meta(self.cfg, "sw"), meta(bank.core), meta(bank.dex), meta(bank.market), meta(self.authority),
            meta(bank.quote), meta(self.quote_vault), meta(coin), meta(self.escrow), meta(TOKEN)]))
        keys = (bank.core, bank.dex, bank.market, bank.quote, self.quote_vault, coin, self.escrow)
        header = pack("<4sBB2x", b"REWM", self.bump, t.data(bank.quote)[44])
        t.assertEqual(t.data(self.cfg), header + b"".join(map(bytes, keys)) + bytes(32) + terms[:24]
                      + bytes(32) + pack("<QQ", word(t, bank.market, 8), min_rate))

    # Read Reward and Epoch fields from the program's records, including after settlement.
    @property
    def epoch(self):
        return Pubkey.from_bytes(self.t.data(self.cfg)[232:264])

    @property
    def epoch_slots(self):
        return word(self.t, self.cfg, 264)

    @property
    def min_batch(self):
        return word(self.t, self.cfg, 272)

    @property
    def rate(self):
        return word(self.t, self.cfg, 280)

    @property
    def epoch_id(self):
        return word(self.t, self.cfg, 288)

    @property
    def active(self):
        return word(self.t, self.cfg, 296)

    @property
    def rollover(self):
        return word(self.t, self.cfg, 304)

    @property
    def pending(self):
        return word(self.t, self.cfg, 312)

    @property
    def min_rate(self):
        return word(self.t, self.cfg, 328)

    @property
    def settled(self):
        return self.t.data(self.epoch)[4] == 1

    @property
    def pot(self):
        return word(self.t, self.epoch, 48)

    @property
    def virtual(self):
        return word(self.t, self.epoch, 56)

    @property
    def total(self):
        return word(self.t, self.epoch, 64)

    @property
    def paid(self):
        return word(self.t, self.epoch, 72)

    @property
    def start_slot(self):
        return word(self.t, self.epoch, 80)

    @property
    def end(self):
        return word(self.t, self.epoch, 88)

    def start_ix(self):
        """Create an unused signing epoch account. Only a successful op 1 changes cfg."""
        bank = self.bank
        epoch = self.t.create(96, self.program)
        return Instruction(self.program, bytes([1]), [
            meta(self.cfg, "w"), meta(epoch, "sw"), meta(bank.dex, "w"), meta(bank.market, "w"),
            meta(self.authority), meta(bank.quote), meta(bank.vault, "w"), meta(self.quote_vault, "w"),
            meta(TOKEN), meta(bank.core)])

    def start(self):
        t = self.t
        previous, carried, balance = self.epoch_id, self.rollover, t.balance(self.quote_vault)
        ix = self.start_ix()
        t.send(ix)
        t.assertEqual(self.epoch, ix.accounts[1].pubkey)
        t.assertEqual(t.data(self.epoch)[:5], b"EPCH\0")
        t.assertEqual((self.epoch_id, self.active, self.total), (previous + 1, self.pot, 0))
        t.assertEqual(self.pot + self.rollover, carried + t.balance(self.quote_vault) - balance)
        t.assertEqual(self.end, self.start_slot + self.epoch_slots)
        return self.epoch

    def bid_ix(self, owner, source, amount, receipt=None):
        fresh = receipt is None
        if fresh:
            receipt = self.t.create(120, self.program)
        return Instruction(self.program, pack("<BQ", 2, amount), [
            meta(self.cfg), meta(self.epoch, "w"), meta(receipt, "sw" if fresh else "w"),
            meta(owner, "s"), meta(source, "w"), meta(self.escrow, "w"), meta(TOKEN)])

    def bid(self, owner, source, amount, receipt=None):
        """Omit receipt for a new bid. Supply the same receipt to increase a bid."""
        t = self.t
        ix = self.bid_ix(owner, source, amount, receipt)
        receipt = ix.accounts[2].pubkey
        prior, total = word(t, receipt, 112), self.total
        source_before, escrow_before = t.balance(source), t.balance(self.escrow)
        t.send(ix)
        t.assertEqual(t.data(receipt), pack("<4s4x32s32s32sQQ", b"BIDR", bytes(self.cfg), bytes(self.epoch),
                                           bytes(owner), self.epoch_id, prior + amount))
        t.assertEqual(self.total, total + amount)
        t.assertEqual((t.balance(source), t.balance(self.escrow)), (source_before - amount, escrow_before + amount))
        return receipt

    def settle_ix(self):
        return Instruction(self.program, bytes([3]), [
            meta(self.cfg, "w"), meta(self.epoch, "w"), meta(self.authority), meta(self.escrow, "w"),
            meta(self.coin, "w"), meta(TOKEN)])

    def settle(self):
        """Burn the bids at or after end and return the quote reserved for claims."""
        t = self.t
        supply, escrow = Mint.from_bytes(t.data(self.coin)).supply, t.balance(self.escrow)
        carried, pending, total = self.rollover, self.pending, self.total
        t.send(self.settle_ix())
        t.assertTrue(self.settled)
        t.assertEqual((self.active, self.rollover, self.pending), (0, carried + self.pot - self.paid,
                                                                  pending + self.paid))
        t.assertEqual(Mint.from_bytes(t.data(self.coin)).supply, supply - total)
        t.assertEqual(t.balance(self.escrow), escrow - total)
        return self.paid

    def claim_ix(self, owner, receipt, dest):
        # Earlier bids remain claimable after another epoch opens.
        epoch = Pubkey.from_bytes(self.t.data(receipt)[40:72])
        return Instruction(self.program, bytes([4]), [
            meta(self.cfg, "w"), meta(epoch), meta(receipt, "w"), meta(owner, "sw"), meta(self.authority),
            meta(self.quote_vault, "w"), meta(dest, "w"), meta(self.bank.quote), meta(TOKEN)])

    def claim(self, owner, receipt, dest):
        t = self.t
        before, vault, pending = t.balance(dest), t.balance(self.quote_vault), self.pending
        t.send(self.claim_ix(owner, receipt, dest))
        amount = t.balance(dest) - before
        t.assertEqual((t.balance(self.quote_vault), self.pending), (vault - amount, pending - amount))
        t.assertEqual(t.vm.get_balance(receipt) or 0, 0)
        return amount

    def reject(self, ix):
        """Require a Reward error and rollback. The bank still charges the transaction fee."""
        t = self.t
        keys = {a.pubkey for a in ix.accounts} - {t.payer}
        before = {k: t.vm.get_account(k) for k in keys}
        signers = {a.pubkey for a in ix.accounts if a.is_signer} | {t.payer}
        t.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer([ix], t.payer, [t.keys[k] for k in signers], t.vm.latest_blockhash())
        result = t.vm.send_transaction(tx)
        t.assertIsInstance(result, FailedTransactionMetadata)
        t.assertIsInstance(result.err(), TransactionErrorInstructionError)
        t.assertNotIn(result.err().err, (Error.ProgramFailedToComplete, Error.ComputationalBudgetExceeded), result)
        t.assertIn(f"Program {self.program} invoke [1]", result.meta().logs())
        t.assertEqual({k: t.vm.get_account(k) for k in keys}, before)
