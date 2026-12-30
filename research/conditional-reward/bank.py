"""Signed research B fixture. CI supplies the compiled programs in build/.

The Core, Insurance and Incentives artifacts are checked against programs.json.
SPL creates the mints and wallets. Only Incentives issues COIN, beginning
with the first completed insurance epoch. No synthetic account writes.
"""
from pathlib import Path
from struct import pack, unpack_from
import sys

from solders.instruction import Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction_metadata import TransactionMetadata

# Import the fork's existing signed transaction helpers, never its spot setup.
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import test_fee_auctions as auction
import test_futarchy_execution as execution

CORE, PROGRAM = auction.CORE, auction.PROGRAM
SYSTEM, TOKEN = auction.SYSTEM, auction.TOKEN
meta, replace = auction.meta, auction.replace
address, PERIOD = execution.address, execution.PERIOD
ADD_TARGET, SET_WEIGHT, SET_RATE, VETO = (
    execution.ADD_TARGET, execution.SET_WEIGHT, execution.SET_RATE, execution.VETO
)


class ConditionalBank(auction.AuctionBank):
    """Real fee accrual, collection and COIN issuance with no LP accounts."""

    send_message = execution.Execution.send_message
    change = execution.Execution.change

    @staticmethod
    def ix(op, accounts, data=b""):
        return Instruction(PROGRAM, bytes([op]) + data, accounts)

    def setUp(self):
        self.vm, self.keys = LiteSVM(), {}
        self.payer, self.dao, self.alice, self.bob = [self.key() for _ in range(4)]
        self.assertIsInstance(self.vm.airdrop(self.payer, 1_000_000_000), TransactionMetadata)
        self.ins, self.inc = Pubkey.new_unique(), Pubkey.new_unique()
        self.load_pinned(CORE, "percolator.so")
        self.load_pinned(self.ins, "insurance_module.so")
        self.load_pinned(self.inc, "incentives_module.so")
        self.vm.add_program_from_file(PROGRAM, auction.BUILD / "conditional.so")
        self.period = PERIOD
        self.coin, self.quote = self.mint(), self.mint()
        self.cfg = self.create(336)
        self.reward = address(PROGRAM, b"rewm", self.cfg)
        self._market()
        self.cash = self.wallet(self.quote, self.reward)
        self.escrow = self.wallet(self.coin, self.reward)
        self.send(self.ix(0, [
            meta(self.cfg, "sw"), meta(CORE), meta(self.dex), meta(self.market), meta(self.reward),
            meta(self.quote), meta(self.cash), meta(self.coin), meta(self.escrow), meta(TOKEN)],
            pack("<4Q", self.period, 100, 1_000, 1)))
        self.assertEqual(self.data(self.cfg)[:4], b"REWM")
        self.assertEqual(self.word(self.cfg, 280), 1_000)
        self.source = self.wallet(self.coin, self.alice)
        self.dest = self.wallet(self.quote, self.alice)
        self.create(88, key=self.dao)
        self.realm = self.dao
        self.assertEqual(self.supply(), 0)
        self.insurance_receipt = auction.FirstEmission.insurance_receipt(self)
        self.distributor, self.target = auction.FirstEmission.first_claim(
            self, self.insurance_receipt, rate=12_500, weight=8_000, limit=2, delay=5)
        self.length, self.origin, self.delay = unpack_from("<3Q", self.data(self.distributor), 128)
        self.genesis = self.origin
        self.assertEqual(self.data(self.distributor)[40:104], bytes(PROGRAM) + bytes(self.realm))
        self.assertGreaterEqual((self.delay - 1) * self.length, self.period + self.length)
        self.realm_auth = address(PROGRAM, b"govv", self.realm)
        self.realm_vault = self.wallet(self.coin, self.realm_auth)
        self.send(self.ix(6, [meta(self.realm, "sw"), meta(self.coin), meta(self.realm_vault),
                              meta(self.realm_auth)], pack("<Q", self.period)))
        self.assertEqual(self.data(self.realm)[:4], b"GVRL")
        self.assertEqual(self.word(self.realm, 40), self.period)
        self.accrue()
        self.assertEqual(self.collect(), 10_000)
        self.assertEqual(self.balances(self.source, self.dest, self.cash, self.escrow),
                         (10_000, 0, 10_000, 0))

    def _market(self):
        # Same Core parameters and accounts as the upstream signed auction fixture.
        self.dex, self.market = self.create(80, CORE), self.create(456, CORE)
        self.vault = address(CORE, b"dvlt", self.dex)
        self.send(Instruction(CORE, bytes(2), [
            meta(self.dex, "sw"), meta(self.payer, "sw"), meta(self.quote), meta(self.vault, "w"),
            meta(TOKEN), meta(SYSTEM)]))
        self.insurance = address(self.ins, b"insp", self.market, bytes(8), bytes(8))
        self.buffer = address(self.ins, b"bufp", self.market, bytes(8), bytes(8))
        terms = pack("<B10Q", 2, 1000, 500, 50, 20, 75, 10**12, 50, 1, 0, 10_000)
        terms += bytes(self.reward) + bytes(self.insurance) + bytes(self.buffer) + bytes(self.payer)
        self.send(Instruction(CORE, terms, [
            meta(self.dex, "w"), meta(self.market, "sw"), meta(self.quote), meta(self.payer)]))
        self.assertEqual(self.data(self.market)[80:112], bytes(self.reward))

    def start_ix(self):
        return self.ix(1, super().start_ix().accounts)

    def collect_ix(self):
        # This account is fresh and signs, as for StartEpoch. Only rollover grows.
        return self.ix(5, super().start_ix().accounts)

    def collect(self):
        ix = self.collect_ix()
        fees = self.word(self.market, 400)
        reserves = self.data(self.market)[360:400]
        cash, vault = self.balances(self.cash, self.vault)
        active, free, claims = unpack_from("<3Q", self.data(self.cfg), 296)
        self.send(ix)
        self.assertEqual(self.word(self.market, 400), 0)
        self.assertEqual(self.data(self.market)[360:400], reserves)
        self.assertEqual(self.balances(self.cash, self.vault), (cash + fees, vault - fees))
        self.assertEqual(unpack_from("<3Q", self.data(self.cfg), 296), (active, free + fees, claims))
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
                          payload + bytes(target) + bytes(self.ins)))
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
        """Incentives half of an atomic veto. The other instruction uses B's ABI."""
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
