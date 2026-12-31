"""Signed B fixture. CI builds the programs from this checkout.

The four program artifacts are checked against programs.json.
SPL creates the mints and wallets. Only Incentives issues COIN, beginning
with the first completed cross-margin buffer epoch. No synthetic account writes.
"""
import json
import unittest
from dataclasses import dataclass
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


ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "build"
CORE, PROGRAM = Pubkey.new_unique(), Pubkey.new_unique()
ADD_TARGET, SET_WEIGHT, SET_RATE, VETO = range(4)
PERIOD = 80


def address(program, tag, *seeds):
    return Pubkey.find_program_address([tag, *map(bytes, seeds)], program)[0]


def meta(key, flags=""):
    return AccountMeta(key, "s" in flags, "w" in flags)


def replace(ix, index, account):
    accounts = ix.accounts
    accounts[index] = account
    return Instruction(ix.program_id, ix.data, accounts)


@dataclass(frozen=True)
class IncentiveChange:
    """Build the original Incentives instruction from an on-chain proposal."""

    incentives: Pubkey
    config: Pubkey
    proposal: Pubkey
    data: bytes

    def apply_instruction(self, rent_payer):
        if len(self.data) != 144 or self.data[:4] != b"GVRP":
            raise ValueError("Expected the original governance proposal layout")
        kind = self.data[5]
        if kind not in (ADD_TARGET, SET_WEIGHT, SET_RATE):
            raise ValueError("Expected an Incentives action")
        key = Pubkey.from_bytes(self.data[48:80])
        accounts = [meta(self.config, "w"), meta(self.proposal)]
        if kind != ADD_TARGET:
            accounts.append(meta(address(self.incentives, b"inca", self.config, self.proposal), "w"))
        accounts.extend([meta(rent_payer, "sw"), meta(SYSTEM)])
        if kind == ADD_TARGET:
            accounts.extend([meta(address(self.incentives, b"inct", self.config, key), "w"), meta(key)])
        elif kind == SET_WEIGHT:
            accounts.append(meta(key, "w"))
        return Instruction(self.incentives, bytes([(9, 12, 4)[kind]]), accounts)


class ConditionalBank(unittest.TestCase):
    """Real Core fees and first-epoch COIN issuance through signed transactions."""

    period = PERIOD
    activation_delay = 5

    def change(self, proposal):
        return IncentiveChange(self.inc, self.distributor, proposal, self.data(proposal))

    def key(self):
        k = Keypair()
        self.keys[k.pubkey()] = k
        return k.pubkey()

    def send(self, ix, *, reject=False):
        signers = {a.pubkey for a in ix.accounts if a.is_signer} | {self.payer}
        if reject:
            touched = {a.pubkey for a in ix.accounts} - {self.payer}
            before = {k: self.vm.get_account(k) for k in touched}
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer([ix], self.payer, [self.keys[k] for k in signers],
                                               self.vm.latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), 1232)
        result = self.vm.send_transaction(tx)
        if reject:
            self.assertIsInstance(result, FailedTransactionMetadata)
            self.assertIsInstance(result.err(), TransactionErrorInstructionError)
            self.assertNotIn(result.err().err, (Error.ProgramFailedToComplete,
                                                Error.ComputationalBudgetExceeded), result)
            self.assertIn(f"Program {ix.program_id} invoke [1]", result.meta().logs())
            self.assertEqual({k: self.vm.get_account(k) for k in touched}, before)
        else:
            self.assertIsInstance(result, TransactionMetadata)
        return result

    def create(self, size, owner=PROGRAM, *, key=None):
        key = key or self.key()
        self.send(create_account(dict(from_pubkey=self.payer, to_pubkey=key, space=size,
                                      lamports=self.vm.minimum_balance_for_rent_exemption(size),
                                      owner=owner)))
        return key

    def mint(self):
        key = self.create(82, TOKEN)
        self.send(Instruction(TOKEN, bytes([20, 6]) + bytes(self.dao) + bytes([0]),
                              [meta(key, "w")]))
        return key

    def wallet(self, mint, owner, amount=0):
        key = self.create(165, TOKEN)
        self.send(Instruction(TOKEN, bytes([18]) + bytes(owner), [meta(key, "w"), meta(mint)]))
        if amount:
            self.assertEqual(mint, self.quote)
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

    @staticmethod
    def ix(op, accounts, data=b""):
        return Instruction(PROGRAM, bytes([op]) + data, accounts)

    def setUp(self):
        self.vm, self.keys = LiteSVM(), {}
        self.payer, self.dao, self.alice, self.bob = [self.key() for _ in range(4)]
        self.assertIsInstance(self.vm.airdrop(self.payer, 1_000_000_000), TransactionMetadata)
        self.buffer_pools, self.inc = Pubkey.new_unique(), Pubkey.new_unique()
        self.load_pinned(CORE, "percolator.so")
        self.load_pinned(self.buffer_pools, "buffer_pools.so")
        self.load_pinned(self.inc, "incentives_module.so")
        self.load_pinned(PROGRAM, "conditional.so")
        self.coin, self.quote = self.mint(), self.mint()
        self.cfg = self.create(328)
        self.reward = address(PROGRAM, b"rewm", self.cfg)
        self.claim_authority = address(PROGRAM, b"rewc", self.cfg)
        self.assertNotEqual(self.reward, self.claim_authority)
        self._market()
        self.cash = self.wallet(self.quote, self.reward)
        self.escrow = self.wallet(self.coin, self.reward)
        self.send(self.ix(0, [
            meta(self.cfg, "sw"), meta(CORE), meta(self.dex), meta(self.market), meta(self.reward),
            meta(self.quote), meta(self.cash), meta(self.coin), meta(self.escrow), meta(TOKEN)],
            pack("<4Q", max(32, self.period), 100, 1_000, 1)))
        self.assertEqual(self.data(self.cfg)[:4], b"REWM")
        self.assertEqual(self.word(self.cfg, 280), 1_000)
        self.assertEqual(self.word(self.cfg, 304), 1)
        self.source = self.wallet(self.coin, self.alice)
        self.dest = self.wallet(self.quote, self.alice)
        self.create(88, key=self.dao)
        self.realm = self.dao
        self.assertEqual(self.supply(), 0)
        self.realm_auth = address(PROGRAM, b"govv", self.realm)
        self.realm_vault = self.wallet(self.coin, self.realm_auth)
        self.send(self.ix(6, [meta(self.realm, "sw"), meta(self.coin), meta(self.realm_vault),
                              meta(self.realm_auth)], pack("<Q", self.period)))
        self.assertEqual(self.data(self.realm)[:4], b"GVRL")
        self.assertEqual(self.word(self.realm, 40), self.period)
        self.cross_margin_receipt = self._cross_margin_receipt()
        self.distributor, self.target = self._first_claim(self.cross_margin_receipt)
        self.length, self.origin, self.delay = unpack_from("<3Q", self.data(self.distributor), 128)
        self.genesis = self.origin
        self.assertEqual(self.data(self.distributor)[40:104], bytes(PROGRAM) + bytes(self.realm))
        self.assertEqual(self.delay, self.activation_delay)
        self.assertGreaterEqual(self.delay * self.length, 2 * self.period)
        self.accrue()
        self.assertEqual(self.collect(), 10_000)
        self.assertEqual(self.balances(self.source, self.dest, self.cash, self.escrow),
                         (10_000, 0, 10_000, 0))

    def _market(self):
        # Same Core parameters and accounts as the upstream signed auction fixture.
        self.dex, self.market = self.create(80, CORE), self.create(472, CORE)
        self.vault = address(CORE, b"dvlt", self.dex)
        self.send(Instruction(CORE, bytes(2), [
            meta(self.dex, "sw"), meta(self.payer, "sw"), meta(self.quote), meta(self.vault, "w"),
            meta(TOKEN), meta(SYSTEM)]))
        self.cross_margin = address(self.buffer_pools, b"insp", self.market, bytes(8), bytes(8))
        self.bankruptcy_buffer = address(self.buffer_pools, b"bufp", self.market, bytes(8), bytes(8))
        terms = pack("<B10Q", 2, 1000, 500, 50, 20, 75, 10**12, 50, 1, 0, 10_000)
        terms += bytes(self.claim_authority) + bytes(self.cross_margin)
        terms += bytes(self.bankruptcy_buffer) + bytes(self.payer)
        # Same test value as upstream Terms::new. The market creator chooses this on chain.
        terms += pack("<Q", 0)
        self.assertEqual(len(terms), 217)
        self.send(Instruction(CORE, terms, [
            meta(self.dex, "w"), meta(self.market, "sw"), meta(self.quote), meta(self.payer)]))
        self.assertEqual(self.data(self.market)[80:112], bytes(self.claim_authority))

    def _cross_margin_receipt(self):
        self.send(Instruction(self.buffer_pools, pack("<B2Q", 0, 0, 0), [
            meta(self.cross_margin, "w"), meta(self.payer, "sw"), meta(self.market), meta(self.dex),
            meta(self.quote), meta(CORE), meta(SYSTEM)]))
        receipt = self.create(128, self.buffer_pools)
        funds = self.wallet(self.quote, self.alice, 100_000)
        self.send(Instruction(self.buffer_pools, pack("<B2Q", 1, 100_000, 1), [
            meta(self.cross_margin, "w"), meta(receipt, "sw"), meta(self.alice, "s"),
            meta(self.dex), meta(self.market, "w"), meta(funds, "w"), meta(self.quote),
            meta(self.vault, "w"), meta(TOKEN), meta(CORE)]))
        self.assertEqual(self.data(receipt)[:4], b"INSR")
        self.assertEqual(self.word(receipt, 8), 99_000)
        self.assertEqual(self.word(self.market, 368), 100_000)
        return receipt

    def init_incentives_ix(self, cfg, auth, delay):
        schedule = pack("<B6Q", 0, 12_500, 0, 12_500, 32, delay, 2)
        return Instruction(self.inc, schedule + bytes(PROGRAM) + bytes(self.realm),
                           [meta(cfg, "sw"), meta(self.coin), meta(auth), meta(self.realm)])

    def initialize_incentives(self, cfg, auth):
        self.send(self.init_incentives_ix(cfg, auth, self.activation_delay))

    def _first_claim(self, receipt):
        cfg = self.create(208, self.inc)
        auth = address(self.inc, b"incm", cfg)
        self.send(Instruction(TOKEN, bytes([6, 0, 1]) + bytes(auth),
                              [meta(self.coin, "w"), meta(self.dao, "s")]))
        self.assertEqual(Mint.from_bytes(self.data(self.coin)).mint_authority, auth)
        # The first cross-margin buffer target receives 10k atoms per epoch in these fixtures.
        self.initialize_incentives(cfg, auth)
        target = address(self.inc, b"inct", cfg, self.cross_margin)
        self.send(Instruction(self.inc, pack("<BB32sQB", 5, 1, bytes(self.buffer_pools), 8_000, 1), [
            meta(cfg, "sw"), meta(target, "w"), meta(self.payer, "sw"), meta(SYSTEM), meta(self.cross_margin)]))
        start = self.word(cfg, 136)
        epoch = address(self.inc, b"incp", target, bytes(8))
        self.send(Instruction(self.inc, pack("<BQ", 1, 0), [
            meta(cfg, "w"), meta(target, "w"), meta(epoch, "w"), meta(self.payer, "sw"), meta(SYSTEM)]))
        chk = address(self.inc, b"incc", cfg, receipt)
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

    def accrue(self):
        """A round trip that charges 20 bps on each opening leg."""
        quantity = 2_500_000
        before = self.word(self.market, 400)
        owners = [self.key() for _ in range(2)]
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
        for pair in ((0, 1), (1, 0)):
            self.send(Instruction(CORE, pack("<BBBQQ", 11, 0, 0, quantity, 0), [
                meta(self.dex), *(meta(portfolios[i], "w") for i in pair),
                *(meta(owners[i], "s") for i in pair), meta(self.market, "w")]))
        self.assertEqual(self.word(self.market, 352), 0)
        fee = (quantity * 20 + 9999) // 10_000
        self.assertEqual(self.word(self.market, 400) - before, len(owners) * fee)

    def free_quote(self):
        """The vault covers both open auction funds and all outstanding claims."""
        active, _, pending = unpack_from("<3Q", self.data(self.cfg), 296)
        free = self.balance(self.cash) - active - pending
        self.assertGreaterEqual(free, 0)
        return free

    def start_ix(self):
        return self.ix(1, [
            meta(self.cfg, "w"), meta(self.create(96), "sw"), meta(self.market),
            meta(self.claim_authority), meta(self.cash), meta(TOKEN)])

    def start(self, expected_pot):
        ix = self.start_ix()
        self.epoch = ix.accounts[1].pubkey
        market = self.vm.get_account(self.market)
        funds = self.balances(self.vault, self.cash)
        free, pending = self.free_quote(), self.word(self.cfg, 312)
        self.send(ix)
        self.assertEqual(self.vm.get_account(self.market), market)
        self.assertEqual(self.balances(self.vault, self.cash), funds)
        self.assertEqual(self.data(self.cfg)[232:264], bytes(self.epoch))
        self.assertEqual(self.word(self.epoch, 48), expected_pot)
        self.assertEqual(self.word(self.cfg, 296), expected_pot)
        self.assertEqual(self.word(self.cfg, 312), pending)
        self.assertEqual(self.free_quote(), free - expected_pot)

    def collect_ix(self):
        return self.ix(5, [
            meta(self.cfg), meta(self.market, "w"), meta(self.claim_authority), meta(self.dex),
            meta(self.quote), meta(self.vault, "w"), meta(self.cash, "w"), meta(TOKEN), meta(CORE)])

    def collect(self):
        ix = self.collect_ix()
        fees = self.word(self.market, 400)
        reserves = self.data(self.market)[360:400]
        cash, vault = self.balances(self.cash, self.vault)
        cfg, free = self.data(self.cfg), self.free_quote()
        self.send(ix)
        self.assertEqual(self.word(self.market, 400), 0)
        self.assertEqual(self.data(self.market)[360:400], reserves)
        self.assertEqual(self.balances(self.cash, self.vault), (cash + fees, vault - fees))
        self.assertEqual(self.data(self.cfg), cfg)
        self.assertEqual(self.free_quote(), free + fees)
        return fees

    def user(self, coin=0, quote=0):
        """A new signer funded from Alice's actual emission and fixture quote."""
        owner = self.key()
        stock = self.wallet(self.coin, owner)
        cash = self.wallet(self.quote, owner, quote)
        if coin:
            supply = self.supply()
            self.send(Instruction(TOKEN, pack("<BQB", 12, coin, 6), [
                meta(self.source, "w"), meta(self.coin), meta(stock, "w"), meta(self.alice, "s")]))
            self.assertEqual(self.supply(), supply)
        self.assertEqual(self.balances(stock, cash), (coin, quote))
        return owner, stock, cash

    def propose(self, kind=SET_RATE, value=7_500, target=None):
        """Sign an original GVRP. Offsets 40, 112 and 120 are ID, value and end slot."""
        if target is None:
            self.assertIn(kind, (SET_RATE, SET_WEIGHT))
            target = self.distributor if kind == SET_RATE else self.target
        proposal = self.create(144)
        number = self.word(self.realm, 48)
        deadline = self.vm.get_clock().slot + self.period
        payload = pack("<BBQ", kind, 2 if kind == ADD_TARGET else 1, value)
        self.send(self.ix(7, [meta(self.realm, "w"), meta(proposal, "sw"), meta(self.coin)],
                          payload + bytes(target) + bytes(self.buffer_pools)))
        raw = self.data(proposal)
        self.assertEqual(raw[:6], b"GVRP" + bytes([0, kind]))
        self.assertEqual(raw[8:40], bytes(self.realm))
        self.assertEqual(self.word(proposal, 40), number)
        self.assertEqual(raw[48:80], bytes(target))
        self.assertEqual(unpack_from("<3Q", raw, 112), (value, deadline, self.supply()))
        self.assertEqual(self.word(self.realm, 48), number + 1)
        return proposal

    def veto(self, proposal):
        return self.propose(VETO, self.word(proposal, 40), proposal)

    def revoke_ix(self, proposal, rent_payer=None):
        """Build the standalone Incentives call for rejection checks."""
        raw = self.data(proposal)
        kind = raw[5]
        target = Pubkey.from_bytes(raw[48:80])
        accounts = [meta(self.distributor, "w"), meta(proposal)]
        if kind == ADD_TARGET:
            added = address(self.inc, b"inct", self.distributor, target)
            accounts += [meta(added, "w"), meta(rent_payer or self.alice, "w")]
        elif kind == SET_WEIGHT:
            accounts.append(meta(target, "w"))
        return Instruction(self.inc, bytes([(11, 10, 8)[kind]]), accounts)
