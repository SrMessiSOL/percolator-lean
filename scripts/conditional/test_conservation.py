"""Conservation across every posting order, including interleaved SPL withdrawals."""
from functools import partialmethod
from itertools import permutations
from struct import unpack_from
import unittest

from test_svm import Market, PASS, FAIL
from solders.token.state import Mint


class SignedConservation(Market):
    lot = 3

    def check_mints(self, burned):
        """All nonzero SPL balances in this fixture, including the original Core vault."""
        quote = self.balances(self.cash, self.buyer[2], self.seller[2])
        self.assertEqual(sum(quote), 10_040)
        self.assertEqual(sum(quote) + self.balance(self.vault), self.quote_supply)
        self.assertEqual(Mint.from_bytes(self.data(self.quote)).supply, self.quote_supply)
        coin = self.balances(self.source, self.escrow, self.buyer[1], self.seller[1])
        self.assertEqual(sum(coin), self.supply())
        self.assertEqual(self.supply() + burned, 10_000)

    def check_sequence(self, outcome, sequence):
        # Fixed examples in atoms, in ticket order PASS bid/ask, FAIL bid/ask.
        # Each row gives the gross USDC change, COIN change and fee. No
        # clearing or fill algorithm from the program is reused as an oracle.
        if outcome == PASS:
            price, spend, burned, held = 6, 90, 45, 100
            # The seller pays on all 23 eligible lots, including six unfilled.
            effects = ((-12, 6, 1), (102, -51, 2), (0, 0, 1), (0, 0, 1))
            final = (16, 6, 109, 24, 9_815)
        else:
            price, spend, burned, held = 4, 20, 12, 0
            effects = ((0, 0, 1), (0, 0, 1), (-5, 3, 1), (25, -15, 1))
            final = (23, 3, 33, 60, 9_984)

        self.buyer, self.seller = self.user(quote=30), self.user(coin=75, quote=10)
        self.quote_supply = Mint.from_bytes(self.data(self.quote)).supply
        self.check_mints(0)
        proposal = self.propose()
        d = self.open_decision(proposal)
        yes, no = self.open_books(d)
        users = (self.buyer, self.seller)
        positions = (self.deposit(d, self.buyer, quote=30),
                     self.deposit(d, self.seller, coin=75, quote=10))
        tickets = [(book, user, self.order(d, book, user, buy, limit, lots))
                   for book, user, buy, limit, lots in (
                       (yes, self.buyer, True, price, 2), (yes, self.seller, False, price, 23),
                       (no, self.buyer, True, 5, 1), (no, self.seller, False, 5, 5))]
        self.assertEqual(self.balances(self.cash, self.escrow), (10_040, 75))
        self.assertEqual(unpack_from("<2Q", self.data(positions[0]), 120), (2, 2))
        self.assertEqual(unpack_from("<2Q", self.data(positions[1]), 120), (3, 2))
        self.seal(d, yes, no)
        self.check_mints(0)
        self.assertEqual(self.free_quote(), 9_800)
        self.send(self.finalize_ix(d, proposal))
        self.assertEqual((self.word(d, 200), self.word(d, 176)), (outcome, held))
        self.assertEqual(self.balances(self.cash, self.escrow), (10_040, 75 - burned))

        pending = set(range(4))
        ledger = [[30, 0], [10, 75]]

        def reconcile():
            self.check_mints(burned)
            paid_fees = sum(fee for i, (_, _, fee) in enumerate(effects) if i not in pending)
            free = self.free_quote()
            self.assertEqual(free, 10_000 - spend - held + paid_fees)
            for i, (_, _, ticket) in enumerate(tickets):
                self.assertEqual(self.word(ticket, 104), int(i not in pending))
            for side, pos in enumerate(positions):
                self.assertEqual(unpack_from("<2Q", self.data(pos), 72), tuple(ledger[side]))
                self.assertEqual(self.word(pos, 128), sum(i % 2 == side for i in pending))

            # Pending tickets contribute their signed gross transfers. Their
            # fees still belong to the position until posting moves them to Reward.
            cash_due = sum(row[0] for row in ledger) + sum(effects[i][0] for i in pending)
            coin_due = sum(row[1] for row in ledger) + sum(effects[i][1] for i in pending)
            self.assertEqual(self.word(self.cfg, 312), self.word(d, 176) + cash_due)
            self.assertEqual(self.balance(self.cash), free + self.word(d, 176) + cash_due)
            self.assertEqual(self.balance(self.escrow), coin_due)

        reconcile()
        for i in sequence:
            side = i % 2
            user = users[side]
            posting = self.post_ix(d, *tickets[i])
            self.send(posting)
            self.send(posting, reject=True)
            pending.remove(i)
            cash, coin, fee = effects[i]
            ledger[side][0] += cash - fee
            ledger[side][1] += coin
            reconcile()
            if any(j % 2 == side for j in pending):
                self.send(self.move_ix(13, d, user), reject=True)
                continue
            # As soon as one position is complete, withdraw it even if the
            # counterparty still has outstanding tickets. Check each SPL leg.
            for asset, op, wallet in ((0, 13, user[2]), (1, 14, user[1])):
                withdrawal = self.move_ix(op, d, user)
                self.send(withdrawal)
                self.assertEqual(self.balance(wallet), ledger[side][asset])
                ledger[side][asset] = 0
                self.send(withdrawal, reject=True)
                reconcile()

        self.assertEqual((*self.balances(self.buyer[2], self.buyer[1],
                                         self.seller[2], self.seller[1]), self.free_quote()), final)
        self.assertEqual(self.balances(self.cash, self.escrow), (final[-1] + held, 0))


# A separate TestCase instance gives each permutation a fresh signed bank.
for result, label in ((PASS, "pass"), (FAIL, "fail")):
    for order in permutations(range(4)):
        name = f"test_{label}_post_{''.join(map(str, order))}"
        setattr(SignedConservation, name, partialmethod(SignedConservation.check_sequence, result, order))


if __name__ == "__main__":
    unittest.main()
