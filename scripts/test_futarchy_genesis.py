#!/usr/bin/env python3
"""End-to-end Genesis, reserves, distribution, admission and slot expiry.

python3 -B scripts/test_futarchy_genesis.py --build build -v

All accounts come from signed transactions. The chosen terms and quantities
are test inputs. Reward collects Core fees independently of the DAO's LP.
The COIN mint belongs to the Incentives PDA before Genesis opens.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from struct import pack, unpack_from
import unittest

from solders.instruction import Instruction
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import ID as SYSTEM, TransferParams, transfer
from solders.token import ID as TOKEN
from solders.token.state import Mint
from solders.transaction_metadata import TransactionMetadata

if __package__:
    from .reward_auction import Auction
    from . import genesis_insurance as bank, test_futarchy_timed as timed
else:
    from reward_auction import Auction
    import genesis_insurance as bank
    import test_futarchy_timed as timed


gov, lp, meta, word = timed.gov, timed.lp, timed.meta, bank.word
BUILD, PROGRAM = lp.BUILD, gov.PROGRAM
START, DEPOSIT_END, VOTE_END, TRIGGER_END, DEADLINE = 20, 30, 40, 50, 60
SUPPLY, LP_COIN, TARGET = 10_000_003, 2_000_003, 2_000_003
STAKE, FEE = 100, lp.BPS
TERMS = (STAKE, FEE, TARGET, 10_000, 100, 20_000, 10, 8, 2, 3_000, 7_000)


def pda(tag, *keys, program=PROGRAM):
    return Pubkey.find_program_address([tag, *map(bytes, keys)], program)[0]


class Genesis:
    def __init__(self, build=None, *, cooldown=0, delay=0, check_addresses=False, vote_end=VOTE_END,
                 trade_fee_bps=0, min_batch=6_000, lp_quote=TARGET):
        build = Path(build or BUILD)
        t = self.t = lp.LP()
        t.vm, t.keys = LiteSVM(), {}
        t.vm.add_program_from_file(PROGRAM, build / "futarchy_genesis.so")
        manifest = json.loads((gov.ROOT / "programs.json").read_text(encoding="utf-8"))
        pinned = next(row for row in manifest if row["entry"] == "Percolator.Incentives.entry")
        binary = (build / pinned["file"]).read_bytes()
        t.assertEqual(sha256(binary).hexdigest(), pinned["sha256"])
        t.vm.add_program(gov.INCENTIVES, binary)
        t.payer, t.alice, t.bob = (t.key() for _ in range(3))
        for key, amount in ((t.payer, 1_000_000_000), (t.bob, 50_000_000)):
            t.assertIsInstance(t.vm.airdrop(key, amount), TransactionMetadata)
        t.vm.warp_to_slot(START)
        t.dao = self.dao = t.create(88, PROGRAM)
        t.mints = self.coin, self.quote = t.mint(t.dao), t.mint(t.dao)
        self.book = t.create(536, PROGRAM)
        a = self.auction = Auction(t, build)
        self.ctx = bank.setup(t, build, cooldown=cooldown, delay=delay,
                              trade_fee_bps=trade_fee_bps, recipient=a.authority)
        a.initialize(self.ctx, self.coin, epoch_slots=32, min_batch=min_batch, rate=1_000_000, min_rate=1)
        self.authority = pda(b"GGEN", self.book)
        self.vault = t.wallet(self.coin, self.authority, SUPPLY)
        t.pool = t.create(lp.SIZE, PROGRAM)
        t.lp = pda(b"FSPT", t.pool)
        self.lp_vault = t.wallet(self.coin, t.lp)
        t.vaults = [self.lp_vault, t.wallet(self.quote, t.lp, lp_quote)]
        t.treasury = [t.wallet(mint, t.dao) for mint in t.mints]

        self.distributor = pda(b"ginc", self.book)
        self.mint_authority = pda(b"incm", self.distributor, program=gov.INCENTIVES)
        t.send(Instruction(TOKEN, bytes([6, 0, 1]) + bytes(self.mint_authority),
                           [meta(self.coin, "w"), meta(t.dao, "s")]))
        t.assertEqual(Mint.from_bytes(t.data(self.coin)).mint_authority, self.mint_authority)
        realm_auth = pda(b"govv", t.dao)
        realm_vault = t.wallet(self.coin, realm_auth)
        t.send(Instruction(PROGRAM, pack("<BQ", 20, gov.END - VOTE_END), [
            meta(t.dao, "sw"), meta(self.coin), meta(realm_vault), meta(realm_auth)]))
        t.assertEqual(t.data(t.dao)[:4], b"GVRL")
        args = pack("<B4Q", 23, START, DEPOSIT_END - START, vote_end - START, DEADLINE - VOTE_END)
        self.begin = Instruction(PROGRAM, args, [meta(self.book, "sw"), meta(t.dao, "s"), *(
            meta(k) for k in (self.coin, self.vault, self.authority, self.quote, self.ctx.insurance,
                              self.ctx.buffer, self.ctx.ins, t.pool, self.lp_vault, t.lp, self.distributor,
                              self.mint_authority, gov.INCENTIVES, a.cfg, a.program,
                              self.ctx.market, a.authority, self.ctx.core))])
        if check_addresses:
            # Each mismatch must roll back the entire opening.
            for index, wrong in ((15, t.create(336, a.program)), (16, self.ctx.ins),
                                 (17, t.create(456, self.ctx.core)), (18, t.key()), (19, self.ctx.ins)):
                t.reject(timed.replace(self.begin, index, meta(wrong)))
            # Even a valid Reward instance for another market cannot be substituted.
            other = Auction(t, build)
            c = bank.create_pools(t, self.ctx.ins, self.ctx.core, recipient=other.authority)
            other.initialize(c, t.mint(t.dao), epoch_slots=32, min_batch=min_batch, rate=1_000_000, min_rate=1)
            alt = self.begin
            for index, key in ((15, other.cfg), (16, other.program), (18, other.authority)):
                alt = timed.replace(alt, index, meta(key))
            t.reject(alt)
            # All accounts now agree except the target mint.
            for index, key in ((6, c.insurance), (7, c.buffer), (17, c.market)):
                alt = timed.replace(alt, index, meta(key))
            t.reject(alt)
            t.reject(timed.replace(self.begin, 12, meta(t.create(208, gov.INCENTIVES))))
            t.reject(timed.replace(self.begin, 9, meta(t.create(lp.SIZE, PROGRAM))))
            t.assertEqual(t.data(self.book), bytes(536))
        t.send(self.begin)
        t.assertEqual(t.data(self.book)[:4], b"GGEN")
        t.assertEqual(unpack_from("<8Q", t.data(self.book), 8),
                      (SUPPLY, SUPPLY, 0, 0, START, DEPOSIT_END, vote_end, vote_end + DEPOSIT_END - START))
        self.voters = t.alice, t.bob
        self.ballots, self.authors, self.recipients, self.wallets = {}, {}, {}, {}
        for voter in self.voters:
            self.ballot(voter)
        self.plan = self.new_plan(t.key())

    def ballot(self, owner):
        if owner not in self.ballots:
            t = self.t
            ballot = pda(b"GBAL", self.book, owner)
            payer = t.bob if owner != t.bob else t.payer
            t.send(Instruction(PROGRAM, bytes([26]), [meta(ballot, "w"), meta(payer, "sw"),
                                                       meta(self.book), meta(owner, "s"), meta(SYSTEM)]))
            t.assertEqual(t.data(ballot)[:4], b"GBAL")
            t.assertEqual(t.data(ballot)[24:88], bytes(self.book) + bytes(owner))
            self.ballots[owner] = ballot
        return self.ballots[owner]

    def plan_ix(self, author, terms=TERMS):
        t = self.t
        return Instruction(PROGRAM, pack("<B11Q", 24, *terms), [
            meta(self.book), meta(t.create(224, PROGRAM), "sw"), meta(author, "s"),
            meta(t.vaults[1]), meta(self.dao)])

    def new_plan(self, author, terms=TERMS):
        t = self.t
        ix = self.plan_ix(author, terms)
        plan = ix.accounts[1].pubkey
        t.send(ix)
        self.authors[plan] = author
        t.assertEqual(t.data(plan)[:4], b"GPLN")
        t.assertEqual(unpack_from("<8Q", t.data(plan), 128), tuple(terms[3:]))
        t.assertEqual(t.data(plan)[192:], bytes(t.vaults[1]))
        return plan

    def append_ix(self, recipient, amount, plan=None):
        plan = plan or self.plan
        entry = self.t.create(80, PROGRAM)
        return Instruction(PROGRAM, pack("<BBQ", 25, recipient == self.lp_vault, amount), [
            meta(self.book), meta(plan, "w"), meta(self.authors[plan], "s"), meta(entry, "sw"), meta(recipient)])

    def append(self, recipient, amount, plan=None):
        ix = self.append_ix(recipient, amount, plan)
        self.t.send(ix)
        entry = ix.accounts[3].pubkey
        self.recipients[entry] = recipient
        self.t.assertEqual(self.t.data(entry)[8:], pack("<Q", amount) + bytes(plan or self.plan) + bytes(recipient))
        return entry

    def deposit(self, owner, kind, amount, *, min_shares=1):
        return bank.deposit(self.t, self.ctx, owner, kind, amount, self.book,
                            self.ballot(owner), min_shares=min_shares)

    def vote_ix(self, owner, plan=None, back=True):
        return Instruction(PROGRAM, bytes([28 if back else 29]), [
            meta(self.book, "w"), meta(plan or self.plan, "w"), meta(self.ballot(owner), "w"), meta(owner, "s")])

    def vote(self, owner, plan=None):
        self.t.send(self.vote_ix(owner, plan))

    def retract(self, owner, plan=None):
        self.t.send(self.vote_ix(owner, plan, False))

    def seal_ix(self, plan=None):
        return Instruction(PROGRAM, bytes([30]), [meta(self.book, "w"), meta(plan or self.plan)])

    def seal(self, plan=None):
        t = self.t
        end = word(t, self.book, 56)
        if t.vm.get_clock().slot < end:
            t.vm.warp_to_slot(end)
        t.send(self.seal_ix(plan))
        t.assertEqual(t.data(self.book)[5], 1)
        t.assertEqual(t.data(self.book)[88:120], bytes(plan or self.plan))

    def claim_ix(self, entry):
        recipient = self.recipients[entry]
        if recipient == self.lp_vault:
            caller, dest = meta(self.dao), self.lp_vault
        else:
            if recipient not in self.wallets:
                self.wallets[recipient] = self.t.wallet(self.coin, recipient)
            caller, dest = meta(recipient, "s"), self.wallets[recipient]
        return Instruction(PROGRAM, bytes([31]), [
            meta(self.book, "w"), meta(entry, "w"), caller, meta(self.vault, "w"), meta(self.coin),
            meta(dest, "w"), meta(self.authority), meta(TOKEN)])

    def claim(self, entry):
        t = self.t
        ix = self.claim_ix(entry)
        dest = ix.accounts[5].pubkey
        prior, remaining, amount = t.balance(dest), word(t, self.book, 16), word(t, entry, 8)
        t.send(ix)
        t.assertEqual(t.balance(dest), prior + amount)
        t.assertEqual(t.data(entry)[5], 1)
        t.assertEqual(word(t, self.book, 16), remaining - amount)
        return dest

    def expire_ix(self):
        return Instruction(PROGRAM, bytes([32]), [meta(self.book, "w"), meta(self.vault, "w"),
                                                  meta(self.coin, "w"), meta(self.authority), meta(TOKEN)])

    def activate_emissions_ix(self, lp_entry, plan=None):
        targets = [pda(b"inct", self.distributor, pool, program=gov.INCENTIVES)
                   for pool in (self.ctx.insurance, self.ctx.buffer)]
        return Instruction(PROGRAM, bytes([40]), [
            meta(self.book), meta(plan or self.plan), meta(lp_entry), meta(self.ctx.insurance),
            meta(self.ctx.buffer), meta(self.coin), meta(self.distributor, "w"), meta(self.mint_authority),
            meta(targets[0], "w"), meta(targets[1], "w"), meta(self.t.bob, "sw"), meta(SYSTEM),
            meta(gov.INCENTIVES)])

    def emission_rent(self):
        cost = self.t.vm.minimum_balance_for_rent_exemption(208)
        need = max(0, cost - (self.t.vm.get_balance(self.distributor) or 0))
        return transfer(TransferParams(from_pubkey=self.t.bob, to_pubkey=self.distributor, lamports=need))

    def install_ix(self, entry, plan=None, fee=FEE):
        t = self.t
        return Instruction(PROGRAM, pack("<BQQQ", 6, fee, 0, 0), [
            meta(t.pool, "sw"), meta(t.dao, "s"),
            *(meta(k) for k in (*t.mints, *t.vaults, *t.treasury, t.lp, self.book, plan or self.plan, entry))])

    def install(self, entry, plan=None, fee=FEE):
        t = self.t
        t.send(self.install_ix(entry, plan, fee))
        t.assertEqual(word(t, t.pool, 8), fee)
        t.assertEqual(t.pools()[0], (*map(t.balance, t.vaults), 0, 0))
        t.send(Instruction(PROGRAM, pack("<B6Q", 16, timed.INTERVAL, timed.DELAY,
                                         *timed.limbs(timed.SCALE), *timed.limbs(timed.SCALE // 40)),
                           [meta(t.pool, "w"), meta(t.dao, "s")]))

    def propose(self, plan=None, *, action=1, value=42, target=None, target_kind=1, receipt_program=None):
        t = self.t
        t.proposal_key = t.create(144, PROGRAM)
        if target is None:
            target = pda(b"inct", self.distributor, self.ctx.insurance, program=gov.INCENTIVES)
        payload = pack("<BBBQ", 21, action, target_kind, value) + bytes(target) + bytes(receipt_program or self.ctx.ins)
        t.send(Instruction(PROGRAM, payload, [
            meta(t.dao, "w"), meta(t.proposal_key, "sw"), meta(self.coin)]))
        t.assertEqual(t.data(t.proposal_key)[:4], b"GVRP")
        t.assertEqual(word(t, t.proposal_key, 128), Mint.from_bytes(t.data(self.coin)).supply)
        self.end = word(t, t.proposal_key, 120)
        t.decision = pda(b"FDEC", t.proposal_key)
        t.send(Instruction(PROGRAM, bytes([17]), [
            meta(t.decision, "w"), meta(t.bob, "sw"), meta(t.proposal_key), meta(t.pool), meta(SYSTEM)]))
        t.assertEqual(word(t, t.decision, 160), 0)
        t.claims_by_asset = [t.claims(mint) for mint in t.mints]
        t.records = [c[0] for c in t.claims_by_asset]
        t.claim_mints = [m for c in t.claims_by_asset for m in c[3:]]
        t.lp_wallets = [t.wallet(m, t.lp) for m in t.claim_mints]
        custody = [meta(k) for k in (*t.vaults, *t.lp_wallets)]
        t.launch = Instruction(PROGRAM, bytes([11]), [
            meta(t.pool, "w"), meta(t.decision), meta(t.proposal_key), *map(meta, t.records), *custody,
            meta(self.coin), meta(self.book), meta(plan or self.plan)])
        t.close = Instruction(PROGRAM, bytes([12]), [meta(t.pool, "w"), meta(t.decision), *custody])
        self.observe = Instruction(PROGRAM, bytes([19]), [meta(t.pool), meta(t.decision, "w")])
        t.settle = gov.finalize(t.proposal_key, t.decision)

    def execution_accounts(self):
        t = self.t
        return [meta(self.book), meta(t.decision), meta(t.proposal_key),
                meta(self.distributor, "w"), meta(gov.INCENTIVES)]

    def execute_ix(self):
        """Build the call from the recorded GVRP. Supply neither an amount nor an authority."""
        t, cfg, inc = self.t, self.distributor, gov.INCENTIVES
        p = t.data(t.proposal_key)
        kind, key = p[5], Pubkey.from_bytes(p[48:80])
        accounts = self.execution_accounts()
        if kind == 0:
            target = pda(b"inct", cfg, key, program=inc)
            accounts += [meta(t.bob, "sw"), meta(SYSTEM), meta(target, "w"), meta(key)]
        elif kind in (1, 2):
            mark = pda(b"inca", cfg, t.proposal_key, program=inc)
            accounts += [meta(mark, "w"), meta(t.bob, "sw"), meta(SYSTEM)]
            if kind == 1:
                accounts.append(meta(key, "w"))
        else:
            raise ValueError("a veto requires the original proposal")
        return Instruction(PROGRAM, bytes([47 - kind]), accounts)

    def veto_ixs(self, original):
        """Bundle the governance cancellation and its pending Incentives effect."""
        t = self.t
        p = t.data(original)
        kind, key = p[5], Pubkey.from_bytes(p[48:80])
        cancel = Instruction(PROGRAM, bytes([1]), [meta(t.proposal_key), meta(original, "w")])
        accounts = self.execution_accounts() + [meta(original)]
        if kind == 0:
            target = pda(b"inct", self.distributor, key, program=gov.INCENTIVES)
            payer = Pubkey.from_bytes(t.data(target)[136:168])
            accounts += [meta(target, "w"), meta(payer, "w")]
        elif kind == 1:
            accounts.append(meta(key, "w"))
        elif kind != 2:
            raise ValueError("a veto cannot target a veto")
        return cancel, Instruction(PROGRAM, bytes([50 - kind]), accounts)

    def lock(self, owner, amount):
        """Return a signed-owner release instruction for this one ticket."""
        t = self.t
        ticket = t.create(144, PROGRAM)
        auth = pda(b"FLCK", ticket)
        escrow = t.wallet(self.coin, auth)
        coins = self.wallets[owner]
        accounts = [meta(t.proposal_key), meta(t.decision, "w"), meta(t.pool), meta(owner, "s"),
                    meta(coins, "w"), meta(self.coin), meta(escrow, "w"), meta(auth), meta(TOKEN)]
        old, balance = word(t, t.decision, 160), t.balance(coins)
        t.send(Instruction(PROGRAM, pack("<BQ", 34, amount), [meta(ticket, "sw"), *accounts]))
        t.assertEqual(t.data(ticket)[8:], pack("<Q", amount) + bytes(t.decision) + bytes(owner)
                      + bytes(self.coin) + bytes(escrow))
        t.assertEqual(word(t, t.decision, 160), old + amount)
        t.assertEqual((t.balance(coins), t.balance(escrow)), (balance - amount, amount))
        return Instruction(PROGRAM, bytes([35]), [meta(ticket, "w"), *accounts])

    def launch(self):
        self.t.launch_check()


class Cycle(unittest.TestCase):
    def _activate_rewards(self):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        # Use a second plan with a non-divisible ramp, a cap and some weight left free.
        terms = (STAKE, FEE, TARGET, 10_003, 137, 10_240, 10, 8, 3, 2_500, 7_000)
        plan = g.new_plan(bob, terms)
        g.deposit(alice, 0, 100_000)
        lost = g.append(g.lp_vault, SUPPLY)
        entry = g.append(g.lp_vault, LP_COIN, plan)
        g.append(alice, SUPPLY - LP_COIN, plan)
        g.vote(alice, plan)
        g.seal(plan)
        self.assertEqual(g.distributor, pda(b"ginc", g.book))
        activate = g.activate_emissions_ix(entry, plan)
        t.reject(activate)
        g.claim(entry)
        t.reject(g.activate_emissions_ix(lost, g.plan))
        t.reject(g.activate_emissions_ix(lost, plan))
        t.vm.warp_to_slot(VOTE_END + 1)
        bad = timed.replace(activate, 9, meta(t.key(), "w"))
        t.reject(g.emission_rent(), bad)
        self.assertIsNone(t.vm.get_account(g.distributor))
        self.assertIsNone(t.vm.get_account(activate.accounts[8].pubkey))
        t.send(g.emission_rent(), activate)
        t.reject(activate)
        return g, terms[3:]

    def _reward_pool(self, g, target, epoch, cap):
        t, inc = g.t, gov.INCENTIVES
        pool = pda(b"incp", target, pack("<Q", epoch), program=inc)
        t.send(Instruction(inc, pack("<BQ", 1, epoch), [
            meta(g.distributor, "w"), meta(target, "w"), meta(pool, "w"),
            meta(t.bob, "sw"), meta(SYSTEM)]))
        self.assertEqual(t.data(pool), pack("<4s4x32s4Q32s", b"INCP", bytes(g.distributor),
                                            epoch, cap, 0, 0, bytes(target)))
        return pool

    def _execution_setup(self, delay=8):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        # Leave one seat and 500 bps free for an AddTarget vote.
        g.extra_reserve = bank.create_pools(t, g.ctx.ins, g.ctx.core).insurance
        terms = (*TERMS[:7], delay, 3, 2_500, 7_000)
        g.plan = g.new_plan(bob, terms)
        g.deposit(alice, 0, 100_000)
        row = g.append(g.lp_vault, LP_COIN)
        holder = g.append(alice, SUPPLY - LP_COIN)
        g.vote(alice)
        g.seal()
        g.claim(row)
        g.claim(holder)
        t.send(g.emission_rent(), g.activate_emissions_ix(row))
        g.install(row)
        self.assertEqual(word(t, g.distributor, 136), VOTE_END)
        return g, alice

    def test_plan_requires_full_veto_period_and_spare_epoch(self):
        g = Genesis()
        t = g.t
        self.assertEqual(word(t, t.dao, 40), 60)
        legacy = g.plan_ix(t.alice)
        t.reject(Instruction(PROGRAM, bytes(legacy.data) + bytes(16), legacy.accounts))
        t.reject(timed.replace(legacy, 1, meta(t.create(240, PROGRAM), "sw")))
        for length, delay in ((10, 7), (11, 7), (59, 3), (10, (1 << 64) - 1), (1 << 63, 3)):
            t.reject(g.plan_ix(t.alice, (*TERMS[:6], length, delay, *TERMS[8:])))
        for length, delay in ((10, 8), (11, 8), (59, 4), (60, 3)):
            g.new_plan(t.alice, (*TERMS[:6], length, delay, *TERMS[8:]))
        # A different, valid realm cannot shorten this book's voting period.
        other = t.create(88, PROGRAM)
        authority = pda(b"govv", other)
        escrow = t.wallet(g.coin, authority)
        t.send(Instruction(PROGRAM, pack("<BQ", 20, 10), [
            meta(other, "sw"), meta(g.coin), meta(escrow), meta(authority)]))
        t.reject(timed.replace(g.plan_ix(t.alice, (*TERMS[:7], 3, *TERMS[8:])), 4, meta(other)))

    def _settle_action(self, g, owner, passed=True):
        """Trade the requested side, finalize its TWAP and release the LP for reuse."""
        t, live = g.t, timed.live
        side = live.PASS if passed else live.FAIL
        plan = Pubkey.from_bytes(t.data(g.book)[88:120])
        supply = Mint.from_bytes(t.data(g.coin)).supply
        coins = g.wallets[owner]
        before = t.balance(coins)
        refund = g.lock(owner, (supply * word(t, plan, 24) + 9_999) // 10_000)
        g.launch()

        # A small order keeps the second round inside the oracle's price cap.
        amount = t.pools()[side][1] // 200
        quote = t.wallet(g.quote, owner, amount)
        trader, totals = [], []
        for i, source in enumerate((coins, quote)):
            yes, no = t.claims_by_asset[i][3:]
            trader.append((source, t.wallet(yes, owner), t.wallet(no, owner)))
            totals.append(t.balance(t.vaults[i]) + (before if i == 0 else amount))
        t.send(t.claim_action(1, pack("<BQ", 3, amount), owner, trader[1]))
        order = Order(t, trader)
        swap = timed.replace(order.swap(side, live.BUY, amount), 2, meta(owner, "s"))
        t.send(live.BUDGET, swap)
        bought = t.balance(trader[0][side])
        self.assertGreater(bought, 0)

        # Each launch resets the observation window relative to the current slot.
        start, last = unpack_from("<QQ", t.data(t.pool), 624)
        self.assertEqual(last, t.vm.get_clock().slot)
        self.assertEqual(start, last + timed.DELAY)
        tick = start + timed.INTERVAL
        self.assertLess(tick, g.end)
        t.vm.warp_to_slot(tick)
        t.send(Instruction(PROGRAM, bytes([18]), [meta(t.pool, "w"), meta(t.decision)]))
        t.vm.warp_to_slot(g.end)
        t.send(g.observe)
        self.assertEqual(t.data(t.decision)[5], 0)
        self.assertEqual(word(t, t.decision, 104), g.end)
        yes, no = (word(t, t.decision, off) + (word(t, t.decision, off + 24) << 64)
                   for off in (88, 96))
        self.assertGreater(min(yes, no), 0)
        self.assertGreater(yes if passed else no, no if passed else yes)
        t.send(t.settle)
        self.assertEqual(t.data(t.decision)[4], side)
        proposal = t.data(t.proposal_key)
        self.assertEqual((proposal[4], proposal[7]), (passed, not passed))
        t.send(refund)
        self.assertEqual(t.balance(coins), before)
        self.assertEqual(word(t, t.decision, 160), 0)

        expected = live.branch(t.pools(), side)
        for i in (0, 1):
            if any(t.balance(k) for k in t.lp_wallets[2 * i:2 * i + 2]):
                t.send(Instruction(PROGRAM, bytes([13 + i]), [
                    meta(t.pool), meta(t.decision), meta(t.lp), *order.asset(i), meta(TOKEN), meta(PROGRAM)]))
        t.send(t.close)
        t.closed(expected)
        for i, wallets in enumerate(trader):
            t.send(t.claim_action(i, bytes([5]), owner, wallets))
            self.assertEqual(t.balance(wallets[0]) + t.balance(t.vaults[i]), totals[i])
        self.assertEqual((t.balance(coins), t.balance(quote)), (before + bought, 0))

    def test_execute_pass_once_and_read_effective_caps(self):
        for kind, value in ((2, 7_500), (1, 2_750), (0, 250)):
            with self.subTest(action=kind):
                g, alice = self._execution_setup()
                t, cfg = g.t, g.distributor
                reserve = g.extra_reserve if kind == 0 else g.ctx.insurance
                target = pda(b"inct", cfg, reserve, program=gov.INCENTIVES)
                g.propose(action=kind, value=value, target=(reserve, target, cfg)[kind])
                call = g.execute_ix()
                t.reject(call)
                self._settle_action(g, alice)
                proposal = t.data(t.proposal_key)
                self.assertEqual(word(t, t.proposal_key, 40), 0)
                t.reject(timed.replace(call, 4, meta(g.ctx.ins)))
                t.reject(Instruction(PROGRAM, call.data + bytes([1]), call.accounts))
                if kind == 1:
                    alternate = pda(b"inct", cfg, g.ctx.buffer, program=gov.INCENTIVES)
                    t.reject(timed.replace(call, 8, meta(alternate, "w")))
                if kind == 0:
                    t.reject(timed.replace(call, 8, meta(g.ctx.buffer)))
                # Submit in the last slot of the epoch, not at its start.
                t.vm.warp_to_slot(g.end + 9)
                t.send(call)
                t.reject(call)
                self.assertEqual(t.data(t.proposal_key), proposal)
                start, length, delay = word(t, cfg, 136), word(t, cfg, 128), word(t, cfg, 144)
                epoch = (t.vm.get_clock().slot - start) // length + delay
                self.assertGreater(start + epoch * length - t.vm.get_clock().slot, 60 + length)
                if kind == 0:
                    self.assertEqual(t.data(target)[8:104], bytes(cfg) + bytes(reserve) + bytes(g.ctx.ins))
                    self.assertEqual(word(t, cfg, 184), 3)
                else:
                    mark = call.accounts[5].pubkey
                    expiry = g.end + (delay + 2) * length
                    self.assertEqual(t.data(mark), pack("<4s4x32s32sQQ32s", b"INCA", bytes(cfg),
                                     bytes(t.proposal_key), 0, expiry, bytes(t.bob)))
                account, offset = (cfg, 168) if kind == 2 else (target, 112)
                self.assertEqual(unpack_from("<QQ", t.data(account), offset), (value, epoch))
                if kind != 0:
                    t.vm.warp_to_slot(start + (epoch - 1) * length)
                    self._reward_pool(g, target, epoch - 1, (10_000 + (epoch - 1) * 100) // 4)
                t.vm.warp_to_slot(start + epoch * length)
                budget = 10_000 + epoch * 100
                rate, weight = (value, 2_500) if kind == 2 else (10_000, value)
                self._reward_pool(g, target, epoch, (budget * rate // 10_000) * weight // 10_000)
                self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY)
                if kind != 0:
                    t.vm.warp_to_slot(expiry)
                    t.send(Instruction(gov.INCENTIVES, bytes([7]), [meta(mark, "w"), meta(t.bob, "w")]))
                    self.assertEqual(t.vm.get_balance(mark) or 0, 0)
                    t.reject(call)

    def test_failed_expired_or_over_budget_action_never_blocks_release(self):
        for case in ("failed", "expired", "over-budget"):
            with self.subTest(case=case):
                g, alice = self._execution_setup()
                t, cfg = g.t, g.distributor
                target = pda(b"inct", cfg, g.ctx.insurance, program=gov.INCENTIVES)
                # 3,001 plus the Buffer's 7,000 would exceed the shared cap by one.
                g.propose(action=1, target=target, value=3_001 if case == "over-budget" else 2_750)
                apply = g.execute_ix()
                before = t.data(cfg), t.data(target)
                self._settle_action(g, alice, passed=case != "failed")
                if case == "expired":
                    t.vm.warp_to_slot(g.end + (word(t, cfg, 144) + 2) * word(t, cfg, 128))
                t.reject(apply)
                self.assertEqual((t.data(cfg), t.data(target)), before)
                self.assertIsNone(t.vm.get_account(apply.accounts[5].pubkey))
                self.assertEqual(word(t, t.decision, 160), 0)
                self.assertEqual(t.data(t.pool)[5], 0)

    def test_veto_before_and_at_incentive_activation(self):
        for kind, value in ((2, 7_500), (1, 2_750), (0, 250)):
            for at_activation in (False, True):
                with self.subTest(action=kind, at_activation=at_activation):
                    g, alice = self._execution_setup(delay=8)
                    t, cfg = g.t, g.distributor
                    reserve = g.extra_reserve if kind == 0 else g.ctx.insurance
                    target = pda(b"inct", cfg, reserve, program=gov.INCENTIVES)
                    key = (reserve, target, cfg)[kind]
                    initial = t.data(cfg)
                    old_target = t.vm.get_account(target)
                    start, length = word(t, cfg, 136), word(t, cfg, 128)
                    g.propose(action=kind, value=value, target=key, target_kind=1, receipt_program=g.ctx.ins)
                    self._settle_action(g, alice, passed=True)
                    original = t.proposal_key
                    number = word(t, original, 40)
                    t.send(g.execute_ix())
                    epoch = (t.vm.get_clock().slot - start) // length + 8
                    due = start + epoch * length
                    record, offset = (cfg, 168) if kind == 2 else (target, 112)
                    self.assertEqual(unpack_from("<QQ", t.data(record), offset), (value, epoch))
                    self.assertEqual(word(t, record, 192 if kind == 2 else 128), number)
                    self.assertEqual(word(t, cfg, 200), 9_500 if kind == 2 else 9_750)

                    # A second market must elect the veto on the same LP.
                    g.propose(action=3, target=original, value=number)
                    self._settle_action(g, alice, passed=True)
                    self.assertLess(t.vm.get_clock().slot, due)
                    t.vm.warp_to_slot(due if at_activation else due - 1)
                    ixs = g.veto_ixs(original)
                    proposal = t.data(original)
                    self.assertEqual(proposal[4], 1)
                    self.assertEqual(t.data(t.proposal_key)[4:6], bytes([1, 3]))
                    if at_activation:
                        # reject checks that instruction two failed and all accounts rolled back.
                        t.reject(*ixs)
                        self.assertEqual(t.data(original), proposal)
                        self.assertEqual(unpack_from("<QQ", t.data(record), offset), (value, epoch))
                    else:
                        if kind == 0:
                            payer = Pubkey.from_bytes(t.data(target)[136:168])
                            refund = t.vm.get_balance(payer) + t.vm.get_balance(target)
                        t.send(*ixs)
                        self.assertEqual(t.data(original), proposal[:4] + b"\x02" + proposal[5:])
                        self.assertEqual(t.data(cfg), initial)
                        if kind == 0:
                            self.assertEqual(t.vm.get_balance(target) or 0, 0)
                            self.assertEqual(t.vm.get_balance(payer), refund)
                            continue
                        self.assertEqual(t.vm.get_account(target), old_target)
                        t.vm.warp_to_slot(due)

                    # Check the effective budget, even when the rate is stored as pending.
                    base = min(word(t, cfg, 120), word(t, cfg, 104) + epoch * word(t, cfg, 112))
                    rate = value if at_activation and kind == 2 else 10_000
                    weight = value if at_activation and kind != 2 else 2_500
                    self._reward_pool(g, target, epoch, (base * rate // 10_000) * weight // 10_000)

    def test_elected_curve_weights_and_epoch_caps(self):
        g, (initial, step, terminal, length, delay, limit, ins, buf) = self._activate_rewards()
        t, cfg, inc = g.t, g.distributor, gov.INCENTIVES
        start = t.vm.get_clock().slot
        self.assertEqual(t.vm.get_account(cfg).owner, inc)
        self.assertEqual(t.data(cfg), pack("<4sB3x32s32s32s13Q", b"INCG", 1, bytes(g.coin),
                                           bytes(PROGRAM), bytes(g.dao), initial, step, terminal, length,
                                           start, delay, limit, 10_000, 0, 0, 2, 0, ins + buf))
        targets = []
        for kind, reserve, weight in ((1, g.ctx.insurance, ins), (2, g.ctx.buffer, buf)):
            target = pda(b"inct", cfg, reserve, program=inc)
            self.assertEqual(t.vm.get_account(target).owner, inc)
            self.assertEqual(t.data(target)[:136], pack("<4sB3x32s32s32s4Q", b"INCT", kind,
                             bytes(cfg), bytes(reserve), bytes(g.ctx.ins), weight, 0, 0, 0))
            targets.append((target, weight))
        for epoch in range(4):
            t.vm.warp_to_slot(start + epoch * length)
            budget = min(terminal, initial + step * epoch)
            for target, weight in targets:
                self._reward_pool(g, target, epoch, budget * weight // 10_000)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY)

    def test_direct_insurance_receipt_mints_from_elected_schedule(self):
        g, (initial, _, _, length, _, _, weight, _) = self._activate_rewards()
        t, ctx, cfg, inc = g.t, g.ctx, g.distributor, gov.INCENTIVES
        start = t.vm.get_clock().slot
        target = pda(b"inct", cfg, ctx.insurance, program=inc)
        cap = initial * weight // 10_000
        pool = self._reward_pool(g, target, 0, cap)

        # Bob deposits directly in Insurance after the election. His wallet
        # owns this receipt. The earlier Genesis deposit belongs to a ballot.
        receipt = t.create(128, ctx.ins)
        source = t.wallet(g.quote, t.bob, 25_000)
        dest = t.wallet(g.coin, t.bob)
        t.send(Instruction(ctx.ins, pack("<BQQ", 1, 25_000, 25_000), [
            meta(ctx.insurance, "w"), meta(receipt, "sw"), meta(t.bob, "s"),
            meta(ctx.dex, "w"), meta(ctx.market, "w"), meta(source, "w"),
            meta(g.quote), meta(ctx.vault, "w"), meta(TOKEN), meta(ctx.core)]))
        self.assertEqual(t.data(receipt)[16:80], bytes(ctx.insurance) + bytes(t.bob))
        self.assertEqual(word(t, receipt, 8), 25_000)
        chk = pda(b"incc", cfg, receipt, program=inc)
        t.send(Instruction(inc, bytes([13]), [meta(cfg), meta(target), meta(chk, "w"),
                                               meta(receipt), meta(t.bob, "sw"), meta(SYSTEM)]))
        t.vm.warp_to_slot(start + length)
        t.send(Instruction(inc, bytes([2, 0]), [meta(cfg), meta(target), meta(pool, "w"),
                                                 meta(chk, "w"), meta(receipt), meta(t.bob, "s")]))
        self.assertEqual(word(t, pool, 56), 25_000)
        self.assertEqual(word(t, chk, 152), 25_000)
        t.vm.warp_to_slot(start + length + length // 2)
        t.send(Instruction(inc, bytes([3]), [meta(cfg), meta(pool, "w"), meta(chk, "w"),
                                             meta(t.bob, "s"), meta(g.coin, "w"), meta(dest, "w"),
                                             meta(g.mint_authority), meta(TOKEN)]))
        self.assertEqual(t.data(chk)[4], 1)
        self.assertEqual(word(t, pool, 64), cap)
        self.assertEqual(t.balance(dest), cap)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY + cap)
        self.assertEqual(word(t, g.book, 16), SUPPLY - LP_COIN)
        self.assertEqual(t.balance(g.vault), SUPPLY - LP_COIN)

    def test_ballot_rewards_for_both_receipts_after_exit(self):
        self._ballot_rewards_after_exit(delay=0)

    def test_submit_score_and_queue_exit_atomically_in_grace_window(self):
        self._ballot_rewards_after_exit(delay=2)

    def _ballot_rewards_after_exit(self, delay):
        g = Genesis(delay=delay)
        t, (alice, bob) = g.t, g.voters
        insured = g.deposit(alice, 0, 100_000)
        buffer = g.deposit(alice, 1, 100_000)
        row = g.append(g.lp_vault, SUPPLY)
        g.vote(alice)
        g.seal()
        g.claim(row)
        t.send(g.emission_rent(), g.activate_emissions_ix(row))
        cfg = g.distributor
        opened = word(t, cfg, 136)
        length = word(t, cfg, 128)
        dest = t.wallet(g.coin, alice)
        other = t.wallet(g.coin, bob)
        ballot_before = t.data(insured.ballot)
        routes = []
        for p, cap in ((insured, 3_000), (buffer, 7_000)):
            target = pda(b"inct", cfg, p.pool, program=gov.INCENTIVES)
            epoch = self._reward_pool(g, target, 0, cap)
            checkpoint = pda(b"incc", cfg, p.receipt, program=gov.INCENTIVES)
            accounts = [meta(g.book), meta(p.ballot), meta(alice, "s"), meta(cfg), meta(target),
                        meta(p.receipt), meta(checkpoint, "w"), meta(gov.INCENTIVES)]
            setup = Instruction(PROGRAM, bytes([42]), [
                accounts[0], meta(p.ballot, "w"), *accounts[2:], meta(SYSTEM)])
            rent = t.vm.minimum_balance_for_rent_exemption(160) - (t.vm.get_balance(checkpoint) or 0)
            t.send(transfer(TransferParams(from_pubkey=t.payer, to_pubkey=checkpoint, lamports=rent)), setup)
            self.assertEqual(t.data(checkpoint)[:4], b"INCK")
            self.assertEqual(t.data(checkpoint)[72:136], bytes(p.receipt) + bytes(p.ballot))
            submit = Instruction(PROGRAM, bytes([43, 0]), [*accounts, meta(epoch, "w")])
            claim = Instruction(PROGRAM, bytes([44]), [*accounts, meta(epoch, "w"), meta(g.coin, "w"),
                meta(dest, "w"), meta(g.mint_authority), meta(TOKEN)])
            routes.append((p, cap, epoch, checkpoint, submit, claim))

        self.assertEqual(t.data(insured.ballot), ballot_before)
        t.vm.warp_to_slot(opened + length)
        for p, cap, epoch, checkpoint, submit, claim in routes:
            t.reject(timed.replace(submit, 2, meta(bob, "s")))
            if delay:
                # A queued balance is excluded at submission time. Record the
                # completed epoch first, in the same transaction as the request.
                request = bank.exit_ix(g.ctx, p, op=36)
                t.reject(submit, timed.replace(request, 2, meta(bob, "s")))
                self.assertEqual(word(t, epoch, 56), 0)
                self.assertEqual(word(t, p.receipt, 88), 0)
                t.send(submit, request)
                self.assertEqual(word(t, p.receipt, 88), 99_000)
                t.reject(bank.exit_ix(g.ctx, p))
            else:
                t.send(submit)
            self.assertEqual(word(t, checkpoint, 152), 99_000)
            self.assertEqual(word(t, epoch, 56), 99_000)
            t.reject(claim)
        if delay:
            t.vm.warp_to_slot(opened + length + delay)
        for p, *_ in routes:
            self.assertEqual(bank.exit(t, g.ctx, p), 99_000)
        self.assertEqual(word(t, insured.ballot, 8), 0)
        t.vm.warp_to_slot(opened + length + length // 2)
        t.reject(timed.replace(routes[0][-1], 6, meta(routes[1][3], "w")))
        paid = 0
        for p, cap, epoch, checkpoint, _, claim in routes:
            t.reject(timed.replace(claim, 10, meta(other, "w")))
            t.send(claim)
            paid += cap
            self.assertEqual(t.balance(dest), paid)
            self.assertEqual(t.balance(other), 0)
            self.assertEqual(t.data(checkpoint)[4], 1)
            self.assertEqual(word(t, epoch, 64), cap)
            self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY + paid)
            t.reject(claim)
        self.assertEqual(t.balance(g.lp_vault), SUPPLY)
        self.assertEqual(word(t, g.book, 16), 0)

    def test_native_auction_burns_and_pays_after_core_closes_without_any_lp(self):
        # Standalone Toly programs. No Genesis program, DAO pool, or LP accounts.
        t = lp.LP()
        t.vm, t.keys = LiteSVM(), {}
        t.payer, t.alice, t.bob = (t.key() for _ in range(3))
        t.assertIsInstance(t.vm.airdrop(t.payer, 1_000_000_000), TransactionMetadata)
        t.vm.warp_to_slot(START)
        t.dao = t.key()
        t.mints = coin, quote = (t.mint(t.dao), t.mint(t.dao))
        source, dest = t.wallet(coin, t.alice, 10_001), t.wallet(quote, t.alice)
        a = Auction(t, BUILD)
        c = bank.setup(t, BUILD, trade_fee_bps=20, recipient=a.authority)
        a.initialize(c, coin, epoch_slots=32, min_batch=6_000, rate=1_000_000, min_rate=1)

        fees = bank.trade_round_trip(t, c, 2_500_000)
        self.assertTrue(bank.resolve_and_close(t, c, a.start))
        self.assertIsNone(t.vm.get_account(c.market))
        self.assertEqual((a.pot, a.virtual), (fees, 10_000))
        first = a.bid(t.alice, source, 10_000)
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), 5_000)
        self.assertEqual((a.pending, a.rollover), (5_000, 5_000))

        # A closed market can still auction its final sub-minimum rollover.
        a.start()
        self.assertEqual((a.pot, a.virtual, a.pending), (5_000, 0, 5_000))
        final = a.bid(t.alice, source, 1)
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), 5_000)
        self.assertEqual(a.claim(t.alice, final, dest), 5_000)
        self.assertEqual(a.claim(t.alice, first, dest), 5_000)
        self.assertEqual((a.pending, a.rollover, t.balance(a.quote_vault)), (0, 0, 0))
        self.assertEqual((t.balance(dest), Mint.from_bytes(t.data(coin)).supply), (fees, 0))
        a.reject(a.start_ix())

    def _auction_holders(self):
        g = Genesis(trade_fee_bps=20, lp_quote=0)
        alice, bob = g.voters
        positions = (g.deposit(alice, 0, 100_000), g.deposit(bob, 1, 100_000))
        row = g.append(g.lp_vault, LP_COIN)
        first = g.append(alice, 4_000_000)
        second = g.append(bob, SUPPLY - LP_COIN - 4_000_000)
        g.vote(alice)
        g.vote(bob)
        g.seal()
        for entry in (row, first, second):
            g.claim(entry)
        self.assertEqual(g.t.balance(g.vault), 0)
        return g, row, positions

    def test_reward_burns_two_holders_bids_without_funding_the_lp(self):
        g, row, _ = self._auction_holders()
        t, a, c = g.t, g.auction, g.ctx
        alice, bob = g.voters
        self.assertEqual(t.data(c.market)[80:112], bytes(a.authority))
        self.assertEqual(bank.trade_round_trip(t, c, 2_500_000), 10_000)
        # The retired op must be unknown even with its full former account list.
        old = Instruction(PROGRAM, bytes([41]), [
            meta(g.book), meta(g.plan), meta(row), meta(t.pool), meta(c.insurance), meta(c.ins),
            meta(c.dex), meta(c.market, "w"), meta(pda(b"gfee", g.book)), meta(t.vaults[1], "w"),
            meta(g.quote), meta(c.vault, "w"), meta(TOKEN), meta(c.core)])
        t.vm.expire_blockhash()
        tx = gov.Transaction.new_signed_with_payer([old], t.payer, [t.keys[t.payer]], t.vm.latest_blockhash())
        result = t.vm.send_transaction(tx)
        self.assertIsInstance(result, gov.FailedTransactionMetadata)
        self.assertEqual(result.err(), gov.TransactionErrorInstructionError(0, gov.Error.InvalidInstructionData))
        self.assertEqual((word(t, c.market, 400), t.balance(t.vaults[1])), (10_000, 0))

        before = t.balance(c.vault)
        a.start()
        self.assertEqual((word(t, c.market, 400), t.balance(c.vault)), (0, before - 10_000))
        self.assertEqual((a.pot, a.virtual, a.total), (10_000, 10_000, 0))
        a.reject(a.start_ix())
        one = a.bid(alice, g.wallets[alice], 1_000)
        a.bid(alice, g.wallets[alice], 2_000, one)
        two = a.bid(bob, g.wallets[bob], 7_000)
        self.assertEqual((a.total, t.balance(a.escrow)), (10_000, 10_000))
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY)
        dest, other = t.wallet(g.quote, alice), t.wallet(g.quote, bob)
        replay = a.claim_ix(alice, one, dest)
        a.reject(replay)
        t.vm.warp_to_slot(a.end - 1)
        a.reject(a.settle_ix())
        t.vm.warp_to_slot(a.end)
        a.reject(a.bid_ix(alice, g.wallets[alice], 1, one))
        self.assertEqual(a.settle(), 5_000)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY - 10_000)
        self.assertEqual((a.pending, a.rollover, t.balance(a.escrow)), (5_000, 5_000, 0))
        a.reject(a.settle_ix())
        a.reject(a.claim_ix(bob, one, other))
        self.assertEqual(a.claim(alice, one, dest), 1_500)
        a.reject(replay)
        self.assertEqual(a.claim(bob, two, other), 3_500)
        self.assertEqual((a.pending, a.rollover, t.balance(a.quote_vault)), (0, 5_000, 5_000))
        a.reject(a.start_ix())  # The live market still needs a full batch.
        self.assertEqual((word(t, c.market, 368), word(t, c.market, 392)), (100_000, 100_000))
        self.assertEqual((t.balance(g.lp_vault), t.balance(t.vaults[1])), (LP_COIN, 0))
        t.reject(g.install_ix(row))

    def test_empty_epoch_rolls_over_and_individual_claims_round_down(self):
        g, _, _ = self._auction_holders()
        t, a = g.t, g.auction
        self.assertEqual(bank.trade_round_trip(t, g.ctx, 2_500_000), 10_000)
        a.start()
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), 0)
        self.assertEqual((a.rollover, a.pending, a.rate), (10_000, 0, 500_000))
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY)
        a.start()
        self.assertEqual((a.epoch_id, a.pot, a.virtual), (2, 10_000, 5_000))
        bids = [(owner, a.bid(owner, g.wallets[owner], 1)) for owner in g.voters]
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), 3)
        for owner, receipt in bids:
            self.assertEqual(a.claim(owner, receipt, t.wallet(g.quote, owner)), 1)
        # Reward reserves floor(20,000 / 5,002), then pays floor(10,000 / 5,002) twice.
        self.assertEqual((a.rollover, a.pending, t.balance(a.quote_vault)), (9_997, 1, 9_998))

    def test_fees_earned_during_an_epoch_survive_resolution(self):
        g = Genesis(trade_fee_bps=20, lp_quote=0)
        t, c, a = g.t, g.ctx, g.auction
        first = bank.trade_round_trip(t, c, 2_500_000)
        a.start()
        later = bank.trade_round_trip(t, c, 1_000_000)
        self.assertEqual((a.active, word(t, c.market, 400)), (first, later))

        def collect_last():
            # The flat market is resolved but the first epoch is unsettled.
            a.reject(a.start_ix())
            self.assertEqual(a.settle(), 0)
            self.assertEqual((a.rollover, word(t, c.market, 400)), (first, later))
            a.start()

        self.assertTrue(bank.resolve_and_close(t, c, collect_last))
        self.assertEqual((a.pot, t.balance(a.quote_vault)), (first + later, first + later))
        self.assertEqual(t.balance(t.vaults[1]), 0)

    def test_reward_claims_live_fees_with_open_positions_and_funded_quote(self):
        g = Genesis(trade_fee_bps=20)
        t, c, a = g.t, g.ctx, g.auction
        owners, positions = bank._fund_traders(t, c, 100_000_000)
        bank._mark(t, c, 1_000_000)
        bank._trade(t, c, owners, positions, 501_000_000)
        before = t.data(c.market)
        self.assertEqual((word(t, c.market, 352), word(t, c.market, 400)), (2, 2_004_000))
        attempt = a.start_ix()
        accounts = attempt.accounts
        accounts[7] = meta(t.vaults[1], "w")
        a.reject(Instruction(a.program, attempt.data, accounts))
        a.start()
        self.assertEqual(t.data(c.market), before[:400] + bytes(8) + before[408:])
        self.assertEqual((a.pot, t.balance(a.quote_vault), t.balance(t.vaults[1])), (2_004_000, 2_004_000, TARGET))
        bank._trade(t, c, owners[::-1], positions[::-1], 501_000_000)
        self.assertEqual(word(t, c.market, 352), 0)

    def test_either_reserve_alone_keeps_the_resolved_market_open(self):
        for kind, balances in ((0, (1_000, 0)), (1, (0, 1_000))):
            with self.subTest(kind=kind):
                g = Genesis(trade_fee_bps=20)
                t, c, a = g.t, g.ctx, g.auction
                position = g.deposit(t.alice, kind, 100_000)
                self.assertEqual(bank.exit(t, c, position), 99_000)
                fees = bank.trade_round_trip(t, c, 1_000_000)
                self.assertFalse(bank.resolve_and_close(t, c, a.start))
                self.assertEqual((word(t, c.market, 368), word(t, c.market, 392)), balances)
                self.assertEqual((word(t, c.market, 400), t.balance(a.quote_vault)), (0, fees))

    def test_resolved_market_without_deposits_closes_after_reward_collects_dust(self):
        g = Genesis(trade_fee_bps=20)
        t, c, a = g.t, g.ctx, g.auction
        fees = bank.trade_round_trip(t, c, 1_000_000)
        self.assertLess(fees, a.min_batch)
        a.reject(a.start_ix())
        self.assertTrue(bank.resolve_and_close(t, c, a.start, on_wind_down=lambda: a.reject(a.start_ix())))
        self.assertIsNone(t.vm.get_account(c.market))
        self.assertEqual((a.pot, a.virtual, t.balance(a.quote_vault)), (fees, 0, fees))
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), 0)
        self.assertEqual((a.rollover, a.pending), (fees, 0))

    def test_final_dust_bid_cannot_sweep_dead_insurance_or_buffer_shares(self):
        g, _, positions = self._auction_holders()
        t, c, a = g.t, g.ctx, g.auction
        for position in positions:
            self.assertEqual(bank.exit(t, c, position), 99_000)
        fees = bank.trade_round_trip(t, c, 1_000_000)
        self.assertLess(fees, a.min_batch)
        a.reject(a.start_ix())
        self.assertFalse(bank.resolve_and_close(t, c, a.start))
        self.assertEqual((a.pot, a.virtual), (fees, 0))
        alice = g.voters[0]
        receipt = a.bid(alice, g.wallets[alice], 1)
        t.vm.warp_to_slot(a.end)
        self.assertEqual(a.settle(), fees)
        self.assertEqual(a.claim(alice, receipt, t.wallet(g.quote, alice)), fees)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY - 1)
        self.assertEqual((a.active, a.pending, a.rollover, t.balance(a.quote_vault)), (0, 0, 0, 0))
        a.reject(a.start_ix())
        self.assertFalse(bank.close_resolved(t, c))
        self.assertEqual((word(t, c.insurance, 16), word(t, c.buffer, 16)), (1_000, 1_000))
        self.assertEqual((word(t, c.market, 368), word(t, c.market, 392), word(t, c.market, 400)),
                         (1_000, 1_000, 0))

    def test_two_reserves_distribution_and_expired_proposal(self):
        g = Genesis(check_addresses=True)
        t, (alice, bob) = g.t, g.voters
        insurance = g.deposit(alice, 0, 100_000)
        buffer = g.deposit(bob, 1, 100_000)
        self.assertEqual(word(t, g.book, 24), 200_000)
        self.assertEqual(t.balance(g.ctx.vault), 200_000)
        for p in (insurance, buffer):
            self.assertEqual(word(t, p.receipt, 8), 99_000)
            self.assertEqual(word(t, p.ballot, 8), 100_000)

        lp_entry = g.append(g.lp_vault, LP_COIN)
        first = g.append(alice, 4_000_000)
        t.reject(g.vote_ix(alice))
        second = g.append(bob, 4_000_000)
        self.assertEqual(word(t, g.plan, 8), SUPPLY)
        t.reject(g.append_ix(alice, 1))
        t.vm.warp_to_slot(DEPOSIT_END)
        g.vote(alice)
        g.vote(bob)
        g.retract(bob)
        self.assertEqual(word(t, g.plan, 16), 100_000)
        g.vote(bob)
        self.assertEqual(word(t, g.plan, 16), 200_000)
        self.assertEqual(word(t, g.book, 32), 200_000)
        g.seal()
        self.assertEqual(word(t, g.book, 80), DEADLINE)
        g.claim(second)
        g.claim(lp_entry)
        g.claim(first)
        t.reject(g.claim_ix(first))
        self.assertEqual((word(t, g.book, 16), t.balance(g.vault)), (0, 0))
        self.assertEqual(sum(map(t.balance, (g.lp_vault, *g.wallets.values()))), SUPPLY)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY)

        g.install(lp_entry)
        g.propose()
        # A fractional minimum requires another whole atom. Deposits from
        # different owners add up, and each ticket refunds independently.
        amount = SUPPLY * STAKE // 10_000
        a = g.lock(alice, amount)
        t.reject(t.launch)
        b = g.lock(bob, 1)
        g.launch()
        t.reject(a)
        t.vm.warp_to_slot(g.end)
        t.reject(b)
        t.send(g.observe)
        self.assertEqual(t.data(t.decision)[5], 1)
        t.send(t.settle)
        self.assertEqual(t.data(t.decision)[4], lp.FAIL)
        self.assertEqual(t.data(t.proposal_key)[7], 1)
        t.send(b)
        self.assertEqual(word(t, t.decision, 160), amount)
        t.send(t.close)
        t.closed((LP_COIN, TARGET, 0, 0))
        t.send(a)
        t.reject(a)
        self.assertEqual(word(t, t.decision, 160), 0)
        self.assertEqual([t.balance(g.wallets[k]) for k in g.voters], [4_000_000, 4_000_000])
        self.assertEqual([t.balance(ix.accounts[7].pubkey) for ix in (a, b)], [0, 0])

    def test_one_ballot_two_pools_and_queued_exit(self):
        g = Genesis(delay=2)
        t, (alice, bob) = g.t, g.voters
        first = g.deposit(alice, 0, 100_000)
        second = g.deposit(alice, 1, 75_000)
        g.deposit(alice, 1, 25_000)
        g.append(g.lp_vault, LP_COIN)
        g.append(alice, SUPPLY - LP_COIN)
        g.vote(alice)
        self.assertEqual(word(t, g.plan, 16), 200_000)
        t.reject(bank.exit_ix(g.ctx, first, op=36))
        t.reject(bank.deposit_ix(t, g.ctx, alice, 1, 1_000, g.book, g.ballot(alice)))
        g.retract(alice)
        self.assertEqual(word(t, g.book, 32), 0)
        t.reject(timed.replace(bank.exit_ix(g.ctx, first, op=36), 2, meta(bob, "s")))
        bank.exit(t, g.ctx, first, op=36)
        bank.exit(t, g.ctx, first, op=39)
        t.reject(bank.exit_ix(g.ctx, first))
        bank.exit(t, g.ctx, first, op=36)
        t.reject(bank.exit_ix(g.ctx, first))
        t.vm.warp_to_slot(START + 2)
        self.assertEqual(bank.exit(t, g.ctx, first), 99_000)
        self.assertEqual(word(t, second.ballot, 8), 100_000)
        self.assertEqual(word(t, g.book, 24), 100_000)
        g.vote(alice)
        self.assertEqual(word(t, g.book, 32), 100_000)
        g.seal()
        bank.exit(t, g.ctx, second, op=36)
        t.vm.warp_to_slot(VOTE_END + 2)
        self.assertEqual(bank.exit(t, g.ctx, second), 99_000)
        self.assertEqual(word(t, g.book, 24), 100_000)
        self.assertEqual(word(t, second.ballot, 8), 0)

    def test_retraction_after_vote_end(self):
        g = Genesis()
        t, (alice, _) = g.t, g.voters
        g.deposit(alice, 0, 100_000)
        g.append(g.lp_vault, SUPPLY)
        g.vote(alice)
        t.vm.warp_to_slot(VOTE_END)
        t.reject(g.vote_ix(alice, back=False))
        t.vm.warp_to_slot(TRIGGER_END - 1)
        t.reject(g.vote_ix(alice, back=False))

    def test_exact_half_turnout_and_exact_half_support(self):
        for split in (False, True):
            with self.subTest(split=split):
                g = Genesis()
                t, (alice, bob) = g.t, g.voters
                first = g.deposit(alice, 0, 100_000)
                second = g.deposit(bob, 1, 100_000)
                g.append(g.lp_vault, SUPPLY)
                g.vote(alice)
                g.vote(alice)
                if split:
                    other = g.new_plan(bob)
                    g.append(g.lp_vault, SUPPLY, other)
                    g.vote(bob, other)
                self.assertEqual(word(t, g.book, 32), 200_000 if split else 100_000)
                self.assertEqual(word(t, g.plan, 16), 100_000)
                t.vm.warp_to_slot(VOTE_END)
                t.reject(g.vote_ix(bob))
                # Bob abstained in the first case. Neither voter nor abstainer
                # can reduce the denominator while a plan can still be sealed.
                t.reject(bank.exit_ix(g.ctx, second))
                t.reject(g.seal_ix())
                if split:
                    t.reject(g.seal_ix(other))
                t.vm.warp_to_slot(TRIGGER_END - 1)
                t.reject(bank.exit_ix(g.ctx, first))
                t.reject(bank.exit_ix(g.ctx, second))
                t.vm.warp_to_slot(TRIGGER_END)
                frozen = t.data(g.book)[24:40]
                self.assertEqual(frozen, pack("<QQ", 200_000, 200_000 if split else 100_000))
                for p in (second, first):
                    self.assertEqual(bank.exit(t, g.ctx, p), 99_000)
                    self.assertEqual(word(t, p.ballot, 8), 0)
                    self.assertEqual(t.data(g.book)[24:40], frozen)
                self.assertEqual(t.balance(g.ctx.vault), 2_000)
                t.reject(g.seal_ix())

    def test_double_majority_by_one_atom_and_last_confirmation_slot(self):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        first = g.deposit(alice, 0, 50_001)
        second = g.deposit(bob, 1, 50_000)
        idle = g.deposit(t.key(), 0, 99_999)
        other = g.new_plan(bob)
        winner = g.append(g.lp_vault, SUPPLY)
        loser = g.append(g.lp_vault, SUPPLY, other)
        g.vote(alice)
        g.vote(bob, other)
        frozen = pack("<QQ", 200_000, 100_001)
        self.assertEqual(t.data(g.book)[24:40], frozen)
        last = TRIGGER_END - 1
        t.vm.warp_to_slot(last)
        t.reject(g.seal_ix(other))
        t.reject(bank.exit_ix(g.ctx, idle))
        g.seal()
        deadline = last + (DEADLINE - VOTE_END)
        self.assertEqual(word(t, g.book, 80), deadline)
        for p, weight in ((idle, 0), (first, 50_001), (second, 50_000)):
            bank.exit(t, g.ctx, p)
            self.assertEqual(word(t, p.ballot, 8), 0)
            self.assertEqual(word(t, p.ballot, 16), weight)
            self.assertEqual(t.data(g.book)[24:40], frozen)
        self.assertEqual((word(t, g.plan, 16), word(t, other, 16)), (50_001, 50_000))
        t.vm.warp_to_slot(deadline - 1)
        t.reject(g.claim_ix(loser))
        g.claim(winner)
        self.assertEqual(t.balance(g.lp_vault), SUPPLY)

    def test_buffer_loss_before_vote_preserves_nominal_weight(self):
        # The signed oracle updates and liquidation take 62 slots.
        g = Genesis(vote_end=START + 70)
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 99_999)
        buffer = g.deposit(bob, 1, 100_000)
        g.append(g.lp_vault, SUPPLY)
        bank.liquidate_short(t, g.ctx, 50_000)
        self.assertLess(t.vm.get_clock().slot, word(t, g.book, 56))
        self.assertEqual(word(t, g.ctx.market, 392), 50_000)
        # Only Bob votes. His nominal deposit still clears quorum.
        g.vote(bob)
        self.assertEqual(word(t, g.plan, 16), 100_000)
        g.seal()
        self.assertEqual(bank.exit(t, g.ctx, buffer), 49_500)
        self.assertEqual(t.data(g.book)[24:40], pack("<QQ", 199_999, 100_000))
        self.assertEqual(word(t, buffer.ballot, 16), 100_000)

    def test_buffer_receipt_after_real_core_liquidation(self):
        for loss in (50_000, 100_000):
            with self.subTest(loss=loss):
                g = Genesis()
                t, (alice, bob) = g.t, g.voters
                insured = g.deposit(alice, 0, 100_000)
                buffer = g.deposit(bob, 1, 100_000)
                g.append(g.lp_vault, SUPPLY)
                g.vote(alice)
                g.vote(bob)
                g.seal()
                frozen = t.data(g.book)[24:40]
                bank.liquidate_short(t, g.ctx, loss)
                self.assertEqual(word(t, buffer.receipt, 8), 99_000)
                if loss < 100_000:
                    # 99,000 of 100,000 shares redeem against 50,000 cash.
                    t.reject(bank.exit_ix(g.ctx, buffer, op=38))
                    t.reject(bank.exit_ix(g.ctx, buffer, minimum=49_501))
                    self.assertEqual(bank.exit(t, g.ctx, buffer, minimum=49_500), 49_500)
                    self.assertEqual(word(t, g.ctx.market, 392), 500)
                else:
                    t.reject(bank.exit_ix(g.ctx, buffer))
                    self.assertEqual(bank.exit(t, g.ctx, buffer, op=38), 0)
                    t.reject(bank.exit_ix(g.ctx, buffer, op=38))
                self.assertEqual(word(t, buffer.ballot, 8), 0)
                self.assertEqual(word(t, insured.ballot, 8), 100_000)
                self.assertEqual(word(t, insured.receipt, 8), 99_000)
                self.assertEqual(t.data(g.book)[24:40], frozen)

    def test_claim_at_last_slot_and_burn_only_unclaimed_atoms(self):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 10_000)
        lp_row = g.append(g.lp_vault, LP_COIN)
        first = g.append(alice, 4_000_000)
        second = g.append(bob, 4_000_000)
        g.vote(alice)
        t.reject(g.seal_ix())
        g.seal()
        t.reject(g.seal_ix())
        t.reject(g.install_ix(lp_row))
        g.claim(lp_row)
        t.reject(g.install_ix(lp_row, fee=FEE + 1))
        t.vm.warp_to_slot(DEADLINE - 1)
        coins = g.claim(first)
        # A transfer made separately from Genesis is outside the expiry burn.
        t.send(Instruction(TOKEN, pack("<BQB", 12, 1, 6), [
            meta(coins, "w"), meta(g.coin), meta(g.vault, "w"), meta(alice, "s")]))
        t.reject(g.expire_ix())
        t.vm.warp_to_slot(DEADLINE)
        t.reject(g.claim_ix(second))
        t.send(g.expire_ix())
        self.assertEqual(word(t, g.book, 16), 0)
        self.assertEqual(t.balance(g.vault), 1)
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, SUPPLY - 4_000_000)
        t.reject(g.claim_ix(second))
        t.reject(g.expire_ix())

    def test_launch_uses_current_supply_after_expiry_burn(self):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 100_000)
        lp_row = g.append(g.lp_vault, LP_COIN)
        first = g.append(alice, 4_000_000)
        unclaimed = 4_000_000
        g.append(bob, unclaimed)
        g.vote(alice)
        g.seal()
        g.claim(lp_row)
        g.claim(first)
        g.install(lp_row)
        g.propose()
        new_supply = SUPPLY - unclaimed
        threshold = (new_supply * STAKE + 9_999) // 10_000
        g.lock(alice, threshold - 1)
        one = g.lock(alice, 1)
        t.reject(t.launch)
        t.vm.warp_to_slot(DEADLINE)
        t.send(g.expire_ix())
        self.assertEqual(Mint.from_bytes(t.data(g.coin)).supply, new_supply)
        self.assertEqual(word(t, t.proposal_key, 128), SUPPLY)
        t.send(one)
        t.reject(t.launch)
        g.lock(alice, 1)
        g.launch()
        self.assertEqual(word(t, t.decision, 160), threshold)

    def test_prelaunch_retraction_then_pass_and_ticket_refund(self):
        g = Genesis()
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 100_000)
        lp_row = g.append(g.lp_vault, LP_COIN)
        claimant = g.append(alice, SUPPLY - LP_COIN)
        g.vote(alice)
        g.seal()
        g.claim(lp_row)
        coins = g.claim(claimant)
        g.install(lp_row)
        g.propose()
        threshold = (SUPPLY * STAKE + 9_999) // 10_000
        prior = g.lock(alice, threshold)
        t.reject(timed.replace(prior, 4, meta(bob, "s")))
        t.send(prior)
        t.reject(prior)
        self.assertEqual(t.balance(coins), SUPPLY - LP_COIN)
        t.reject(t.launch)
        refund = g.lock(alice, threshold)
        g.launch()
        t.reject(refund)

        # Buy PASS claims with actual split USDC. This trader only needs
        # conditional quote tokens to trade and conditional COIN to receive.
        live = timed.live
        quote = t.wallet(g.quote, alice, 250_000)
        trader = []
        for i, source in enumerate((coins, quote)):
            yes, no = t.claims_by_asset[i][3:]
            trader.append((source, t.wallet(yes, alice), t.wallet(no, alice)))
        t.send(t.claim_action(1, pack("<BQ", 3, 250_000), alice, trader[1]))
        order = Order(t, trader)
        t.send(live.BUDGET, order.swap(live.PASS, live.BUY, 250_000))
        self.assertGreater(t.balance(trader[0][live.PASS]), 0)
        tick = Instruction(PROGRAM, bytes([18]), [meta(t.pool, "w"), meta(t.decision)])
        t.vm.warp_to_slot(VOTE_END + timed.DELAY + timed.INTERVAL)
        t.send(tick)
        t.vm.warp_to_slot(g.end)
        t.send(g.observe)
        t.reject(refund)
        t.send(t.settle)
        self.assertEqual(t.data(t.decision)[4], live.PASS)
        self.assertEqual(t.data(t.proposal_key)[4], 1)
        t.send(refund)
        self.assertEqual(t.balance(coins), SUPPLY - LP_COIN)
        self.assertEqual(word(t, t.decision, 160), 0)
        t.reject(refund)
        expected = live.branch(t.pools(), live.PASS)
        for i in (0, 1):
            if any(t.balance(k) for k in t.lp_wallets[2 * i:2 * i + 2]):
                t.send(Instruction(PROGRAM, bytes([13 + i]), [
                    meta(t.pool), meta(t.decision), meta(t.lp), *order.asset(i), meta(TOKEN), meta(PROGRAM)]))
        t.send(t.close)
        t.closed(expected)
        for i in (0, 1):
            t.send(t.claim_action(i, bytes([5]), alice, trader[i]))
        self.assertEqual(t.balance(coins) + t.balance(g.lp_vault), SUPPLY)
        self.assertEqual(t.balance(quote) + t.balance(t.vaults[1]), TARGET + 250_000)


class Order:
    """Reuse the live exchange ABI with the trader's Genesis-funded wallets."""
    asset, swap = timed.live.History.asset, timed.live.History.swap

    def __init__(self, t, wallets):
        self.t, self.wallets = t, wallets


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
