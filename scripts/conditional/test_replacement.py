"""Signed replacement of a pending action while its original veto is live."""
from struct import unpack_from
import unittest

from test_delivery import Delivery, SET_RATE, SET_WEIGHT, ADD_TARGET, PASS, VOID, meta, replace
from bank import Error, address


class SignedReplacement(Delivery):
    def open_later_veto(self):
        # The second proposal has already reserved its own two caps.
        self.vm.warp_to_slot(self.vm.get_clock().slot + 3)
        self.counter = self.veto(self.proposal)
        opening = self.open_veto_ix(self.counter)
        self.session = opening.accounts[0].pubkey
        self.send(opening)
        prefix = self.finalize_ix(self.session, self.counter)
        self.deliver = self.ix(22, [
            *prefix.accounts, meta(self.original), meta(self.proposal, "w"),
            meta(self.distributor, "w"), meta(self.watch, "w"), meta(self.inc), meta(self.alice, "w"),
            meta(self.mark)])

    def replace_action(self, kind, *, staggered):
        self.approve(kind)
        self.schedule()
        if not staggered:
            self.challenge()
        if kind == SET_RATE:
            new = self.propose(SET_RATE, 6_000)
            decision = self.open_decision(new)
        else:
            new_weight = 1_500 if kind == ADD_TARGET else 8_500
            new = self.propose(SET_WEIGHT, new_weight, self.watch)
            opening = replace(self.open_decision_ix(new), 4, meta(self.watch))
            self.send(opening)
            decision = opening.accounts[0].pubkey
        if staggered:
            self.open_later_veto()
        self.assertEqual((self.word(self.cfg, 304), self.word(self.session, 168)), (9_700, 100))

        yes, no = self.open_books(self.session)
        buyer, seller = self.user(0, 10), self.user(3, 2)
        self.deposit(self.session, buyer, quote=10)
        self.deposit(self.session, seller, coin=3, quote=2)
        orders = []
        for book, price, lots in ((yes, 7, 3), (no, 5, 2)):
            orders.append((book, buyer, self.order(self.session, book, buyer, True, price, 1)))
            orders.append((book, seller, self.order(self.session, book, seller, False, price, lots)))
        self.send(self.deliver, reject=True)

        self.paired(decision, 6, 5)
        self.send(self.finalize_ix(decision, new))
        self.assertEqual((self.word(decision, 200), self.data(new)[4]), (PASS, 1))
        now = self.vm.get_clock().slot
        self.assertLess(now, self.deadline)
        if staggered:
            self.assertLess(now, self.word(self.session, 152))
            self.send(self.deliver, reject=True)
        else:
            self.assertEqual(now, self.word(self.session, 152))
            self.seal(self.session, yes, no)
            # A 7/5 veto against 6/5 would otherwise spend 14 and burn two lots.
            self.assertEqual((self.word(self.session, 264), self.word(self.session, 280)), (14, 2))

        application = self.change(new).apply_instruction(self.alice)
        if kind == ADD_TARGET:
            # Governance + Incentives case 3c (#492). Even a smaller weight
            # must leave the first pending value and its proposal ID intact.
            mark = address(self.inc, b"inca", self.distributor, new)
            self.assertIsNone(self.vm.get_account(mark))
            refusal = self.send(application, reject=True)
            self.assertEqual(refusal.err().err, Error.InvalidArgument)
            self.assertIsNone(self.vm.get_account(mark))
            self.assertEqual((self.data(self.distributor), self.data(self.added)), self.scheduled)
            pending = self.data(new), self.data(decision)
            rent = self.vm.get_balance(self.added)
            self.assertGreater(rent, 0)
            refund = self.vm.get_balance(self.alice) + rent
            self.seal(self.session, yes, no)
            self.send(replace(self.deliver, 13, meta(self.bob, "w")), reject=True)
            self.resolve(PASS)
            self.assertFalse(self.vm.get_balance(self.added))
            self.assertEqual(self.vm.get_balance(self.alice), refund)
            self.assertEqual((self.data(new), self.data(decision)), pending)
            self.assertEqual((self.supply(), self.word(self.session, 176)), (9_998, 86))
            for order in orders:
                self.send(self.post_ix(self.session, *order))
            self.withdraw(self.session, buyer, coin=1, quote=1)
            self.withdraw(self.session, seller, coin=0, quote=21)
            self.vm.warp_to_slot(self.deadline)
            self.send(self.release_ix(self.session))
            # Four fees earned, 14 spent, 100 still held by the second decision.
            self.assertEqual((self.word(self.cfg, 304), self.word(decision, 176)), (9_890, 100))
            return

        self.send(application)
        epoch = (now - self.origin) // self.length + self.delay
        if kind == SET_RATE:
            self.assertEqual(unpack_from("<5Q", self.data(self.distributor), 160),
                             (10_000, 6_000, epoch, 1, self.word(new, 40)))
        else:
            self.assertEqual(unpack_from("<3Q", self.data(self.watch), 112),
                             (new_weight, epoch, self.word(new, 40)))
        self.assertEqual((self.word(self.cfg, 304), self.word(decision, 176)), (9_800, 100))
        self.scheduled = self.data(self.distributor), self.data(self.watch)
        replacement = self.data(new), self.data(decision)
        self.resolve(VOID)
        self.assertEqual(self.vm.get_clock().slot, now)
        self.assertEqual((self.word(self.session, 176), self.word(self.cfg, 304)), (0, 9_900))
        self.send(self.release_ix(self.session), reject=True)
        self.send(self.release_ix(self.original), reject=True)
        for order in orders:
            self.send(self.post_ix(self.session, *order), reject=True)
        self.withdraw(self.session, buyer, coin=0, quote=10)
        self.withdraw(self.session, seller, coin=3, quote=2)
        self.assertEqual((self.supply(), self.word(self.cfg, 304)), (10_000, 9_900))
        self.assertEqual((self.data(new), self.data(decision)), replacement)
        self.assertEqual((self.data(self.distributor), self.data(self.watch)), self.scheduled)

    def test_replacement_voids_cleared_stronger_veto(self):
        self.replace_action(SET_RATE, staggered=False)

    def test_replacement_refunds_open_veto_before_its_end_slot(self):
        self.replace_action(SET_RATE, staggered=True)

    def test_new_weight_preserved_after_revocation_market(self):
        self.replace_action(SET_WEIGHT, staggered=False)

    def test_first_weight_cannot_supersede_addition_while_veto_trades(self):
        self.replace_action(ADD_TARGET, staggered=True)


if __name__ == "__main__":
    unittest.main()
