#!/usr/bin/env python3
"""Exercise spot, transferable claims, veto and the pinned Incentives program together.

The bank supplies only the governance records, observed prices and Incentives config.
The System and classic SPL programs create all mints, token accounts and balances.
"""
import argparse
import hashlib
import json
import unittest
from pathlib import Path
from struct import pack

from solders.account import Account
from solders.instruction import Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.token import ID as TOKEN
from solders.token.state import TokenAccount, Mint
from solders.transaction import Transaction
from solders.transaction_metadata import TransactionMetadata

if __package__:
    from . import test_futarchy as gov
    from .test_futarchy_claims import meta
else:
    import test_futarchy as gov
    from test_futarchy_claims import meta

BUILD = gov.ROOT / "build"
SPOT = Pubkey.new_unique()


class Flow(unittest.TestCase):
    def setUp(self):
        self.vm = LiteSVM()
        self.keys = {}
        self.payer, self.dao, self.alice, self.bob = (self.key() for _ in range(4))
        self.assertIsInstance(self.vm.airdrop(self.payer, 1_000_000_000), TransactionMetadata)
        pinned = next(p for p in json.loads((gov.ROOT / "programs.json").read_text())
                      if p["entry"] == "Percolator.Incentives.entry")
        incentives = (BUILD / "incentives_module.so").read_bytes()
        self.assertEqual(hashlib.sha256(incentives).hexdigest(), pinned["sha256"])
        self.vm.add_program(gov.INCENTIVES, incentives)
        self.vm.add_program_from_file(SPOT, BUILD / "futarchy_spot.so")
        self.vm.add_program_from_file(gov.PROGRAM, BUILD / "futarchy_claims.so")
        self.vm.warp_to_slot(gov.END - 1)

    def key(self):
        k = Keypair()
        self.keys[k.pubkey()] = k
        return k.pubkey()

    def send(self, *ix):
        signs = {a.pubkey for i in ix for a in i.accounts if a.is_signer} | {self.payer}
        self.vm.expire_blockhash()
        tx = Transaction.new_signed_with_payer(ix, self.payer, [self.keys[k] for k in signs],
                                               self.vm.latest_blockhash())
        self.assertLessEqual(len(bytes(tx)), 1232)
        self.assertIsInstance(self.vm.send_transaction(tx), TransactionMetadata)

    def create(self, size, owner):
        key = self.key()
        self.send(create_account(dict(from_pubkey=self.payer, to_pubkey=key, space=size,
                                      lamports=self.vm.minimum_balance_for_rent_exemption(size),
                                      owner=owner)))
        return key

    def mint(self, authority):
        key = self.create(82, TOKEN)
        self.send(Instruction(TOKEN, bytes([20, 6]) + bytes(authority) + bytes([0]), [meta(key, "w")]))
        return key

    def wallet(self, mint, owner, quantity=0):
        key = self.create(165, TOKEN)
        self.send(Instruction(TOKEN, bytes([18]) + bytes(owner), [meta(key, "w"), meta(mint)]))
        if quantity:
            self.send(Instruction(TOKEN, pack("<BQ", 7, quantity),
                                  [meta(mint, "w"), meta(key, "w"), meta(self.dao, "s")]))
        return key

    def data(self, key):
        return self.vm.get_account(key).data

    def balance(self, key):
        return TokenAccount.from_bytes(self.data(key)).amount

    def test_spot_to_claims_to_veto(self):
        pool = self.create(736, SPOT)
        lp = Pubkey.find_program_address([b"FSPT", bytes(pool)], SPOT)[0]
        coin, usdc = self.mint(self.dao), self.mint(self.dao)
        x, y = 2_000_003, 1_000_007
        base, quote = self.wallet(coin, lp, x), self.wallet(usdc, lp, y)
        coin_fees, usdc_fees = self.wallet(coin, self.dao), self.wallet(usdc, self.dao)
        self.send(Instruction(SPOT, pack("<BQQQ", 0, 37, 0, 0), [
            meta(pool, "sw"), meta(self.dao, "s"), meta(coin), meta(usdc), meta(base),
            meta(quote), meta(coin_fees), meta(usdc_fees), meta(lp)]))
        gross = 50_001
        net = gross * 9963 // 10000
        bought = net * x // (y + net)
        cash = self.wallet(usdc, self.alice, gross)
        a, b = self.wallet(coin, self.alice), self.wallet(coin, self.bob)
        buy = Instruction(SPOT, pack("<BQQ", 2, gross, bought), [
            meta(pool, "w"), meta(self.alice, "s"), meta(cash, "w"), meta(usdc), meta(quote, "w"),
            meta(base, "w"), meta(coin), meta(a, "w"), meta(lp), meta(TOKEN)])
        sweep = Instruction(SPOT, bytes([4]), [meta(pool, "w"), meta(quote, "w"), meta(usdc),
                                                meta(usdc_fees, "w"), meta(lp), meta(TOKEN)])
        self.send(buy, sweep)
        self.assertEqual([self.balance(k) for k in (cash, a, base, quote, usdc_fees)],
                         [0, bought, x - bought, y + net, gross - net])

        # Bootstrap only the part of governance not yet issued by the program.
        cfg = pack("<4sB3x32s32s32s13Q", b"INCG", 1, bytes(gov.OTHER), bytes(gov.PROGRAM),
                   bytes(gov.REALM), 100, 1, 1000, 10, 50, 2, 8, 10_000, 7_500, 7, 1, 7, 250)
        target = gov.proposal(passed=1, kind=2, value=7_500, end=gov.END - 1)
        for key, data in [(gov.CONFIG, cfg), (gov.PROPOSAL, target),
                          (gov.VETO, gov.veto_record(passed=0)),
                          (gov.MARKET, gov.market(key=gov.VETO, number=8))]:
            owner = gov.INCENTIVES if key == gov.CONFIG else gov.PROGRAM
            self.vm.set_account(key, Account(5_000_000, data, owner, False, gov.U64_MAX))

        record = self.create(176, gov.PROGRAM)
        auth = Pubkey.find_program_address([b"FCLM", bytes(record)], gov.PROGRAM)[0]
        escrow = self.wallet(coin, auth)
        yes, no = self.mint(auth), self.mint(auth)
        ay, an = self.wallet(yes, self.alice), self.wallet(no, self.alice)
        by, bn = self.wallet(yes, self.bob), self.wallet(no, self.bob)
        self.send(Instruction(gov.PROGRAM, bytes([2]), [
            meta(record, "sw"), meta(gov.MARKET), meta(coin), meta(escrow),
            meta(yes), meta(no), meta(auth)]))

        def move(data, who, underlying, up, down):
            return Instruction(gov.PROGRAM, data, [
                meta(record, "w"), meta(gov.MARKET), meta(who, "s"), meta(underlying, "w"),
                meta(coin), meta(escrow, "w"), meta(yes, "w"), meta(up, "w"), meta(no, "w"),
                meta(down, "w"), meta(auth), meta(TOKEN)])

        self.send(move(pack("<BQ", 3, bought), self.alice, a, ay, an))
        self.assertEqual([self.balance(k) for k in (a, escrow, ay, an)], [0, bought, bought, bought])
        self.send(Instruction(TOKEN, pack("<BQB", 12, bought, 6),
                              [meta(ay, "w"), meta(yes), meta(by, "w"), meta(self.alice, "s")]))
        self.vm.warp_to_slot(gov.END)
        cancel = Instruction(gov.INCENTIVES, bytes([8]), [meta(gov.CONFIG, "w"), meta(gov.PROPOSAL)])
        # The same decision executes the veto and pays the new holder of the winning claim.
        self.send(gov.finalize(gov.VETO), gov.APPLY_VETO, cancel, move(bytes([5]), self.bob, b, by, bn))
        self.assertEqual(self.data(gov.PROPOSAL), gov.status(target, 2))
        self.assertEqual(self.data(gov.CONFIG), cfg[:168] + bytes(16) + cfg[184:192] + bytes(8) + cfg[200:])
        self.send(move(bytes([5]), self.alice, a, ay, an))
        self.assertEqual([self.balance(k) for k in (escrow, a, b)], [0, 0, bought])
        self.assertEqual([Mint.from_bytes(self.data(m)).supply for m in (yes, no)], [0, 0])
        self.assertEqual(self.balance(base) + self.balance(b), x)
        self.assertEqual(self.balance(quote) + self.balance(usdc_fees), y + gross)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=BUILD)
    args, remaining = parser.parse_known_args()
    BUILD = args.build
    unittest.main(argv=[__file__, *remaining])
