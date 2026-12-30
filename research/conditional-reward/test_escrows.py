import unittest
from collections import Counter

from auction import Batch
from escrows import Clock, Hold, Session
from test_auction import POLICY, ROUND, YES, book, sell, trial

KEY = ("realm", "address", 7)
OTHER = ("realm", "other", 7)
CLOCK = Clock(0, 32, 5, 80)
PASS = (YES + (sell("x", 5, 100),), book(4))
STRONG = (PASS[0], book(3))
FAIL = (book(4), YES)
VOID = ((), YES)
CASH = Counter(b=200, s=200, x=200)
STOCK = Counter(s=10, x=100)


def recorded(session, pair):
    session.record(session.key, 0, session.start, pair, CASH, STOCK)
    return session


def decided(pair):
    h = Hold(KEY, CLOCK, 0, 200, 100, 100, POLICY, POLICY, ceiling_case="strict")
    decision = recorded(Session(KEY, POLICY, 0, 80, 100), pair)
    h.finish(80, decision)
    return h


class VetoTests(unittest.TestCase):
    def test_funding_and_tight_clock(self):
        with self.assertRaises(ValueError):
            Hold(KEY, CLOCK, 0, 199, 100, 100, POLICY, POLICY, ceiling_case="strict")
        self.assertTrue(CLOCK.safe())
        self.assertFalse(Clock(0, 32, 4, 80).safe())
        self.assertEqual(min(CLOCK.activation(s) - s - 1 for s in range(32)), 128)
        for epoch in range(1, 13):
            for delay in range(1, 8):
                for duration in range(1, 60):
                    c = Clock(13, epoch, delay, duration)
                    self.assertEqual(c.safe(), all(
                        s + duration + epoch < c.activation(s) for s in range(13, 13 + epoch)))

    def test_both_budgets_survive_no_new_revenue(self):
        h = decided(PASS)
        self.assertEqual((h.free, h.veto), (10, 100))
        h.schedule(KEY, 95)
        self.assertEqual(h.activate, 224)
        with self.assertRaises(ValueError):
            h.start_veto(OTHER, 96)
        veto = recorded(h.start_veto(KEY, 96), STRONG)
        with self.assertRaises(ValueError):
            h.finish_veto(176, OTHER)
        receipt = h.finish_veto(176, KEY)
        self.assertTrue(h.revoked)
        self.assertEqual((receipt.spent, h.free, h.veto), (90, 10, 10))
        self.assertGreater(veto.result.fees_future.total(), 0)
        with self.assertRaises(ValueError):
            h.finish_veto(177, KEY)
        with self.assertRaises(ValueError):
            h.expire(223)
        h.expire(224)
        self.assertEqual(h.free, 20)
        with self.assertRaises(ValueError):
            h.expire(225)

    def test_missed_window_does_not_create_pass(self):
        for pair in [VOID, FAIL]:
            h = decided(pair)
            self.assertFalse(h.approved)
            self.assertEqual(h.free, 200)
            with self.assertRaises(ValueError):
                h.schedule(KEY, 95)
        h = decided(PASS)
        h.schedule(KEY, 95)
        veto = recorded(h.start_veto(KEY, 96), VOID)
        receipt = h.finish_veto(176, KEY)
        self.assertEqual(receipt.returned_quote, veto.cash)
        self.assertEqual(receipt.returned_coin, veto.stock)
        self.assertFalse(h.revoked)
        self.assertEqual(h.activate, 224)
        self.assertEqual(h.veto, 100)
        h.expire(224)
        self.assertEqual(h.free, 110)

    def test_late_schedule_extends_hold_and_unscheduled_expires(self):
        h = decided(PASS)
        last = h.deadline - 1
        h.schedule(KEY, last)
        with self.assertRaises(ValueError):
            h.expire(last + 1)
        with self.assertRaises(ValueError):
            h.start_veto(KEY, h.deadline - 80)
        h.expire(h.deadline)
        self.assertEqual(h.free, 110)
        h = decided(PASS)
        h.expire(h.deadline)
        with self.assertRaises(ValueError):
            h.schedule(KEY, h.deadline)

    def test_before_scheduling(self):
        h = decided(PASS)
        recorded(h.start_veto(KEY, 81), STRONG)
        h.finish_veto(161, KEY)
        with self.assertRaises(ValueError):
            h.schedule(KEY, 162)

    def test_session_identity_time_and_backing(self):
        s = Session(KEY, trial(ROUND, ROUND), 0, 160, 200)
        for key, index, slot in [(OTHER, 0, 0), (KEY, 1, 80), (KEY, 0, 80)]:
            with self.assertRaises(ValueError):
                s.record(key, index, slot, PASS, CASH, STOCK)
        with self.assertRaises(ValueError):
            s.record(KEY, 0, 0, PASS, Counter(), STOCK)
        recorded(s, PASS)
        with self.assertRaises(ValueError):
            recorded(s, PASS)
        with self.assertRaises(ValueError):
            s.record(KEY, 1, 80, PASS, CASH, STOCK)
        self.assertEqual(s.books, (PASS,))

    def test_missed_delivery_refunds_everything(self):
        h = decided(PASS)
        h.schedule(KEY, 95)
        veto = recorded(h.start_veto(KEY, 96), STRONG)
        with self.assertRaises(ValueError):
            h.finish_veto(h.deadline, KEY)
        h.expire(h.deadline)
        self.assertFalse(h.revoked)
        self.assertEqual((h.veto, h.free, h.veto_outcome), (0, 110, "LATE"))
        self.assertEqual(veto.result.fees_future.total(), 0)
        self.assertEqual(veto.result.returned_coin, veto.stock)
        self.assertEqual(veto.result.returned_quote, veto.cash)
        self.assertEqual((veto.result.spent, veto.result.burned), (0, 0))
        with self.assertRaises(ValueError):
            h.finish_veto(h.deadline + 1, KEY)
        with self.assertRaises(ValueError):
            h.expire(h.deadline + 1)

    def test_terms_are_precommitted(self):
        with self.assertRaises(ValueError):
            Hold(KEY, CLOCK, 0, 200, 100, 100, POLICY, trial(ROUND, ROUND), ceiling_case="strict")
        h = Hold(KEY, CLOCK, 0, 200, 100, 100, POLICY, POLICY, ceiling_case="strict")
        with self.assertRaises(ValueError):
            h.finish(80, Session(KEY, POLICY, 1, 81, 100))
        other = trial(Batch(80, 10, 2))
        with self.assertRaises(ValueError):
            h.finish(80, Session(KEY, other, 0, 80, 100))
