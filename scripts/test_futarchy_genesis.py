#!/usr/bin/env python3
"""End-to-end Genesis, reserves, distribution, admission and slot expiry.

python3 -B scripts/test_futarchy_genesis.py --build build -v

All accounts come from signed transactions. The chosen terms and quantities
are test inputs. The LP can start empty and collect trading fees from Core. Genesis assigns
the COIN mint to the Incentives PDA before Genesis opens.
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
    from . import genesis_insurance as bank, test_futarchy_timed as timed
else:
    import genesis_insurance as bank
    import test_futarchy_timed as timed


gov, lp, meta, word = timed.gov, timed.lp, timed.meta, bank.word
BUILD, PROGRAM = lp.BUILD, gov.PROGRAM
START, DEPOSIT_END, VOTE_END, TRIGGER_END, DEADLINE = 20, 30, 40, 50, 60
SUPPLY, LP_COIN, TARGET = 10_000_003, 2_000_003, 2_000_003
STAKE, FEE = 100, lp.BPS
TERMS = (STAKE, FEE, TARGET, 10_000, 100, 20_000, 10, 2, 2, 3_000, 7_000)


def pda(tag, *keys, program=PROGRAM):
    return Pubkey.find_program_address([tag, *map(bytes, keys)], program)[0]


class Genesis:
    def __init__(self, build=None, *, cooldown=0, delay=0, check_addresses=False, vote_end=VOTE_END,
                 core_fees=False, floors=(0, 0)):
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
        self.fee_authority = pda(b"gfee", self.book)
        self.ctx = bank.setup(t, build, cooldown=cooldown, delay=delay,
                              trade_fee_bps=20 if core_fees else 0, recipient=self.fee_authority)
        self.authority = pda(b"GGEN", self.book)
        self.vault = t.wallet(self.coin, self.authority, SUPPLY)
        t.pool = t.create(lp.SIZE, PROGRAM)
        t.lp = pda(b"FSPT", t.pool)
        self.lp_vault = t.wallet(self.coin, t.lp)
        t.vaults = [self.lp_vault, t.wallet(self.quote, t.lp, 0 if core_fees else TARGET)]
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
                              self.mint_authority, gov.INCENTIVES))])
        if check_addresses:
            # Keep the valid PDA and vault accounts. Only change one seed.
            # The entire initialization must roll back in both cases.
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
        self.plan = self.new_plan(t.key(), floors=floors)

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

    def new_plan(self, author, terms=TERMS, *, floors=(0, 0)):
        t = self.t
        plan = t.create(240, PROGRAM)
        t.send(Instruction(PROGRAM, pack("<B13Q", 24, *terms, *floors),
                           [meta(self.book), meta(plan, "sw"), meta(author, "s"), meta(t.vaults[1])]))
        self.authors[plan] = author
        t.assertEqual(t.data(plan)[:4], b"GPLN")
        t.assertEqual(unpack_from("<8Q", t.data(plan), 128), tuple(terms[3:]))
        t.assertEqual(unpack_from("<2Q", t.data(plan), 192), floors)
        t.assertEqual(t.data(plan)[208:], bytes(t.vaults[1]))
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

    def collect_ix(self, row, plan=None):
        t, c = self.t, self.ctx
        return Instruction(PROGRAM, bytes([41]), [
            meta(self.book), meta(plan or self.plan), meta(row), meta(t.pool), meta(c.insurance), meta(c.ins),
            meta(c.dex), meta(c.market, "w"), meta(self.fee_authority), meta(t.vaults[1], "w"),
            meta(self.quote), meta(c.vault, "w"), meta(TOKEN), meta(c.core)])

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

    def propose(self, plan=None):
        t = self.t
        t.proposal_key = t.create(144, PROGRAM)
        payload = pack("<BBBQ", 21, 1, 1, 42) + bytes(self.ctx.insurance) + bytes(self.ctx.ins)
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
        terms = (STAKE, FEE, TARGET, 10_003, 137, 10_240, 10, 2, 3, 2_500, 7_000)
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
        g = Genesis()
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
            t.send(submit)
            self.assertEqual(word(t, checkpoint, 152), 99_000)
            self.assertEqual(word(t, epoch, 56), 99_000)
            t.reject(claim)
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

    def test_core_fees_fill_only_the_elected_quote_vault(self):
        g = Genesis(core_fees=True, floors=(100_000, 100_000))
        t, (alice, bob) = g.t, g.voters
        m, dest = g.ctx.market, t.vaults[1]
        g.deposit(alice, 0, 100_000)
        g.deposit(bob, 1, 100_000)
        row = g.append(g.lp_vault, LP_COIN)
        other = g.append(alice, SUPPLY - LP_COIN)
        g.vote(alice)
        g.vote(bob)
        g.seal()
        collect = g.collect_ix(row)
        self.assertEqual((word(t, m, 400), t.balance(dest)), (0, 0))
        self.assertEqual(bank.trade_round_trip(t, g.ctx, 250_000_000), 1_000_000)
        t.reject(collect)
        g.claim(row)
        g.claim(other)
        t.send(g.emission_rent(), g.activate_emissions_ix(row))
        t.reject(g.collect_ix(other))
        alternate = t.wallet(g.quote, t.lp, TARGET)
        t.reject(timed.replace(collect, 9, meta(alternate, "w")))
        t.reject(timed.replace(collect, 3, meta(t.create(lp.SIZE, PROGRAM))))
        t.reject(timed.replace(collect, 4, meta(g.ctx.buffer)))
        t.reject(timed.replace(g.install_ix(row), 5, meta(alternate)))
        prior = t.balance(g.ctx.vault)
        t.send(collect)
        self.assertEqual(t.balance(g.ctx.vault), prior - 1_000_000)
        self.assertEqual((word(t, m, 400), t.balance(dest)), (0, 1_000_000))
        t.reject(collect)
        t.reject(g.install_ix(row))

        self.assertEqual(bank.trade_round_trip(t, g.ctx, 251_000_000), 1_004_000)
        prior = t.balance(g.ctx.vault)
        t.send(collect)
        self.assertEqual((word(t, m, 400), t.balance(dest)), (3_997, TARGET))
        self.assertEqual(t.balance(g.ctx.vault), prior - (TARGET - 1_000_000))
        self.assertEqual((word(t, m, 368), word(t, m, 392)), (100_000, 100_000))
        t.reject(collect)
        t.reject(timed.replace(g.install_ix(row), 5, meta(alternate)))
        g.install(row)
        t.reject(collect)
        self.assertEqual((word(t, m, 400), t.balance(dest), t.balance(alternate)),
                         (3_997, TARGET, TARGET))

    def test_core_fees_require_both_elected_floors(self):
        for insurance, buffer in ((99_999, 100_001), (100_001, 99_999)):
            with self.subTest(insurance=insurance, buffer=buffer):
                g = Genesis(core_fees=True, floors=(100_000, 100_000))
                t, (alice, bob) = g.t, g.voters
                g.deposit(alice, 0, insurance)
                g.deposit(bob, 1, buffer)
                row = g.append(g.lp_vault, SUPPLY)
                g.vote(alice)
                g.vote(bob)
                g.seal()
                g.claim(row)
                fees = bank.trade_round_trip(t, g.ctx)
                self.assertGreater(fees, TARGET)
                t.reject(g.collect_ix(row))
                self.assertEqual((word(t, g.ctx.market, 400), t.balance(t.vaults[1])), (fees, 0))

    def test_core_fees_collect_with_open_positions(self):
        g = Genesis(core_fees=True, floors=(100_000, 100_000))
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 100_000)
        g.deposit(bob, 1, 100_000)
        row = g.append(g.lp_vault, SUPPLY)
        g.vote(alice)
        g.vote(bob)
        g.seal()
        g.claim(row)
        collect = g.collect_ix(row)
        t.reject(collect)
        owners, portfolios = bank._fund_traders(t, g.ctx, 100_000_000)
        bank._mark(t, g.ctx, 1_000_000)
        bank._trade(t, g.ctx, owners, portfolios, 501_000_000)
        self.assertEqual(word(t, g.ctx.market, 352), 2)
        self.assertEqual(word(t, g.ctx.market, 400), 2_004_000)
        t.send(collect)
        self.assertEqual((word(t, g.ctx.market, 352), word(t, g.ctx.market, 400)), (2, 3_997))
        self.assertEqual((word(t, g.ctx.market, 368), word(t, g.ctx.market, 392)), (100_000, 100_000))
        bank._trade(t, g.ctx, owners[::-1], portfolios[::-1], 501_000_000)
        self.assertEqual(word(t, g.ctx.market, 352), 0)
        t.reject(collect)
        self.assertEqual((word(t, g.ctx.market, 400), t.balance(t.vaults[1])), (3_997, TARGET))

    def test_core_fees_stay_in_core_through_wind_down_and_resolution(self):
        g = Genesis(core_fees=True, floors=(100_000, 100_000))
        t, (alice, bob) = g.t, g.voters
        g.deposit(alice, 0, 100_000)
        g.deposit(bob, 1, 100_000)
        row = g.append(g.lp_vault, SUPPLY)
        g.vote(alice)
        g.vote(bob)
        g.seal()
        g.claim(row)
        m = g.ctx.market
        accrued = bank.trade_round_trip(t, g.ctx)
        self.assertGreater(accrued, TARGET)
        t.vm.warp_to_slot(word(t, m, 288) + word(t, m, 264) + 1)
        for op, status in ((14, 1), (16, 2)):
            t.send(Instruction(g.ctx.core, bytes([op]), [meta(m, "w")]))
            self.assertEqual(t.data(m)[4], status)
            t.reject(g.collect_ix(row))
            self.assertEqual((word(t, m, 400), t.balance(t.vaults[1])), (accrued, 0))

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
