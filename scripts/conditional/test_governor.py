"""Run the distributor cases of governance_and_incentives_tests.rs with B.

In a_veto_stops_a_pending_change the governor counts votes. Here the same
Incentives instructions consume GVRP records decided by signed auctions.
The cross-margin fixture supplies the COIN, initial weight and epoch clock.
Case 3c also runs with a live veto and a rent refund in test_replacement.py.
"""
import unittest

from test_delivery import Delivery, PASS, VOID, SET_RATE, SET_WEIGHT, ADD_TARGET
from bank import PROGRAM, Error, Instruction, meta, replace


class SignedGovernorSubstitution(Delivery):
    def setUp(self):
        super().setUp()
        self.assertEqual(self.vm.get_account(self.realm).owner, PROGRAM)
        self.assertEqual(self.vm.get_account(self.distributor).owner, self.inc)
        self.assertEqual(self.data(self.distributor)[40:104], bytes(PROGRAM) + bytes(self.realm))

    def cancel(self):
        self.challenge()
        self.paired(self.session, 7, 5)
        self.resolve(PASS)
        self.release(self.session)
        self.assertEqual(self.word(self.cfg, 304), 10_000)

    def refused(self, ix):
        result = self.send(ix, reject=True)
        self.assertEqual(result.err().err, Error.InvalidArgument)

    def check_pool(self, target, cap):
        epoch = (self.vm.get_clock().slot - self.origin) // self.length
        opening = self.pool_ix(target, epoch)
        self.send(opening)
        pool = opening.accounts[2].pubkey
        self.assertEqual(self.vm.get_account(pool).owner, self.inc)
        self.assertEqual(self.data(pool)[:4], b"INCP")
        self.assertEqual(self.data(pool)[72:104], bytes(target))
        self.assertEqual((self.word(pool, 40), self.word(pool, 48)), (epoch, cap))
        self.send(opening, reject=True)

    def test_vetoed_rate_cannot_cancel_a_fresh_proposal_for_the_same_rate(self):
        # Case 2. A new proposal gets a fresh veto even for the identical value.
        self.approve(SET_RATE, value=300)
        self.schedule()
        first = self.proposal
        self.cancel()
        self.check_pool(self.target, 10_000)
        self.approve(SET_RATE, value=300)
        self.assertGreater(self.word(self.proposal, 40), self.word(first, 40))
        self.schedule()
        self.assertEqual(self.data(self.mark)[:4], b"INCA")
        self.assertEqual(self.data(self.mark)[40:72], bytes(self.proposal))
        self.refused(self.revoke_ix(first))
        self.assertEqual(self.data(self.distributor), self.scheduled[0])
        self.cancel()
        self.check_pool(self.target, 10_000)

    def test_weight_and_addition_veto_then_reuse_the_same_target(self):
        # Cases 3a and 3b. Both cancellations restore the original 8,000 bps.
        self.approve(SET_WEIGHT)
        self.schedule()
        self.assertEqual(self.word(self.distributor, 200), 9_000)
        self.cancel()
        self.assertEqual(self.word(self.distributor, 200), 8_000)
        self.approve(ADD_TARGET, value=1_000)
        self.schedule()
        first, target = self.proposal, self.added
        self.assertIsNone(self.vm.get_account(self.mark))
        self.assertEqual((self.word(self.distributor, 184), self.word(self.distributor, 200)), (2, 9_000))
        self.cancel()
        self.assertFalse(self.vm.get_balance(target))
        self.assertEqual((self.word(self.distributor, 184), self.word(self.distributor, 200)), (1, 8_000))
        self.approve(ADD_TARGET, value=2_000)
        self.schedule()
        self.assertEqual(self.added, target)
        self.refused(self.revoke_ix(first))
        self.assertEqual((self.word(self.distributor, 184), self.word(self.distributor, 200)), (2, 10_000))
        self.release(self.original)
        self.check_pool(target, 2_500)
        self.approve(SET_WEIGHT, value=9_000)
        self.refused(self.apply_ix)
        self.assertIsNone(self.vm.get_account(self.mark))
        self.assertEqual(self.word(self.distributor, 200), 10_000)
        self.release(self.original)

    def test_deadline_keeps_the_rate_and_only_the_payer_recovers_the_mark(self):
        # Case 4. A late veto cannot change an effective rate. B voids it.
        self.approve(SET_RATE, value=500)
        self.schedule()
        self.challenge()
        self.paired(self.session, 7, 5)
        self.vm.warp_to_slot(self.deadline)
        self.resolve(VOID)
        self.check_pool(self.target, 500)
        close = Instruction(self.inc, bytes([7]), [meta(self.mark, "w"), meta(self.alice, "w")])
        self.refused(close)
        self.vm.warp_to_slot(self.word(self.mark, 80))
        wrong = self.send(replace(close, 1, meta(self.bob, "w")), reject=True)
        self.assertEqual(wrong.err().err, Error.IllegalOwner)
        rent = self.vm.get_balance(self.mark)
        self.assertGreater(rent, 0)
        refund = self.vm.get_balance(self.alice) + rent
        self.send(close)
        self.assertEqual(self.vm.get_balance(self.alice), refund)
        self.assertFalse(self.vm.get_balance(self.mark))
        self.send(self.apply_ix, reject=True)

    def test_cut_releases_room_only_when_the_pool_opens(self):
        # Case 5 (#411). The very same approved addition can be retried.
        self.approve(SET_WEIGHT, value=1_000)
        self.schedule()
        self.release(self.original)
        self.approve(ADD_TARGET, value=6_000)
        self.refused(self.apply_ix)
        self.assertIsNone(self.vm.get_account(self.added))
        self.assertEqual(self.word(self.distributor, 200), 8_000)
        self.check_pool(self.target, 1_250)
        self.assertEqual(self.word(self.distributor, 200), 1_000)
        self.schedule()
        self.assertEqual(self.word(self.distributor, 200), 7_000)
        self.release(self.original)
        self.check_pool(self.added, 7_500)

    def test_cut_to_zero_opens_exactly_one_empty_pool(self):
        self.approve(SET_WEIGHT, value=0)
        self.schedule()
        self.release(self.original)
        self.check_pool(self.target, 0)
        self.assertEqual(self.word(self.distributor, 200), 0)
        epoch = (self.deadline - self.origin) // self.length + 1
        self.vm.warp_to_slot(self.origin + epoch * self.length)
        self.refused(self.pool_ix(self.target, epoch))


if __name__ == "__main__":
    unittest.main()
