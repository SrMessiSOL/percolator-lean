import unittest
from collections import Counter
from fractions import Fraction

from auction import (Batch, Order, Trial, bounds, compared, escrow, native, peaks,
                     profile, quote, settle_unique_trial)


def buy(who, limit, lots):
    return Order(who, True, limit, lots)


def sell(who, limit, lots):
    return Order(who, False, limit, lots)


def book(price, lots=1):
    return (buy("b", price, lots), sell("s", price, lots))


def trial(*windows):
    return Trial(tuple(range(1, 9)), windows, 1, Fraction(1, 100), 10**12, "up")


def settle(rule, books):
    cash, stock, _ = escrow(rule, books)
    return settle_unique_trial(rule, books, cash, stock, sum(b.pot for b in rule.schedule))


ROUND = Batch(80, 100, 2)
POLICY = trial(ROUND)
YES = book(5)
NO = book(6) + (buy("b2", 4, 1),)


class AuctionTests(unittest.TestCase):
    def test_original_is_not_residual(self):
        self.assertEqual(native(120000, 1200, [400]), (30000, [30000], 0, 90000))
        self.assertEqual(native(10, 1, [1, 1, 1]), (7, [2, 2, 2], 1, 3))
        self.assertEqual(native(10, 0, []), (0, [], 0, 10))
        r = Batch(1, 120000, 1200)
        cfg = Trial((49, 50, 51), (r,), 1, Fraction(1, 1000), 10**12, "up")
        side = (buy("b", 50, 100), sell("s", 50, 500))
        a = quote(cfg, r, side)
        self.assertEqual((a.price, a.crossed, a.burned, a.spent), (50, 100, 400, 20000))

    def test_pot_does_not_vote(self):
        side = YES + (sell("x", 5, 300),)
        for pot in [0, 1, 4, 5, 100, 10000]:
            q = quote(POLICY, Batch(1, pot, 2), side)
            self.assertEqual((q.price, q.crossed), (5, 1))
            self.assertLessEqual(q.spent, pot)
            self.assertLessEqual(q.spent, native(pot, 2, [q.burned])[0])
        self.assertIsNone(quote(POLICY, ROUND, side[1:]))

    def test_losing_coalition_and_split(self):
        split = tuple(sell(who, 4, 1) for who in ("x", "y", "z"))
        self.assertEqual(settle(POLICY, [(YES, NO)]).outcome, "FAIL")
        for i in range(3):
            b = NO + split[:i] + split[i + 1:]
            self.assertEqual(peaks(profile(POLICY.ticks, b), 1), [4])
        books = [(YES, NO + split)]
        a = settle(POLICY, books)
        self.assertEqual(a.outcome, "PASS")
        self.assertEqual(a.burned, 0)
        self.assertEqual(a.spent, 0)
        for who in ("x", "y", "z"):
            self.assertEqual(a.returned_coin[who], 1)
            self.assertGreater(a.fees_future[who], 0)
        # Even the order outside both queues is charged if it accepts the price.
        capped = quote(POLICY, Batch(1, 4, 1), NO + split)
        self.assertEqual(capped.sells["z"], 0)
        self.assertGreater(capped.fees["z"], 0)
        self.assertEqual(capped.fees["s"], 0)
        self.assertEqual(bounds(POLICY, books, 1), None)

    def test_fee_exposure_across_worlds(self):
        books = [(YES, book(4))]
        cash, stock, fees = escrow(POLICY, books)
        self.assertEqual(stock["s"], 1)
        self.assertEqual(cash["b"], 5 + fees["b"])
        self.assertEqual(fees["b"], 2)
        self.assertEqual(fees["s"], 2)
        with self.assertRaises(ValueError):
            settle_unique_trial(POLICY, books, Counter(b=100), stock, 100)
        a = settle(POLICY, books)
        self.assertEqual(a.fees_future, fees)
        self.assertEqual(a.returned_quote, Counter(s=5))
        self.assertEqual(a.returned_coin, Counter(b=1))
        self.assertEqual(a.carry, 100)

    def test_no_liquidity_fully_unwinds_earlier_batches(self):
        cfg = trial(ROUND, ROUND)
        good = (YES + (sell("x", 5, 50),), book(4))
        for books in [[good], [good, (YES, ())], [good, ((sell("x", 5, 1),), NO)]]:
            a = settle(cfg, books)
            cash, stock, _ = escrow(cfg, books)
            self.assertEqual((a.outcome, a.spent, a.burned, a.carry), ("VOID", 0, 0, 200))
            self.assertEqual((a.returned_quote, a.returned_coin), (cash, stock))
            self.assertEqual(a.fees_future, Counter())

    def test_ambiguity_is_not_a_settlement_rule(self):
        plateau = (buy("b", 7, 1), sell("s", 5, 1))
        self.assertEqual(compared(POLICY, [(plateau, book(4))]), ("VOID", "PASS"))
        self.assertEqual(compared(POLICY, [(plateau, book(6))]), ("VOID", "INDETERMINATE"))
        self.assertEqual(compared(POLICY, [(plateau, book(8))]), ("VOID", "FAIL"))
        self.assertIsNone(quote(POLICY, ROUND, plateau))
        self.assertEqual(compared(POLICY, [(YES, YES)]), ("FAIL", "FAIL"))

    def test_duration_not_sample_count_and_no_cap_reuse(self):
        cfg = trial(Batch(1, 10, 1), Batch(3, 100, 1))
        books = [(book(2), book(6)), (book(6) + (sell("x", 6, 50),), book(4))]
        a = settle(cfg, books)
        self.assertEqual((a.outcome, a.spent, a.burned, a.carry), ("PASS", 90, 15, 20))
        cash, stock, _ = escrow(cfg, books)
        with self.assertRaises(ValueError):
            settle_unique_trial(cfg, books, cash, stock, 109)

    def test_selected_world_only_and_fixed_grid(self):
        a = settle(POLICY, [(book(4), book(5) + (sell("x", 5, 25),))])
        self.assertEqual((a.outcome, a.spent, a.burned, a.carry), ("FAIL", 90, 18, 10))
        self.assertEqual(a.returned_coin["x"], 7)
        self.assertEqual(a.returned_coin["b"], 1)
        self.assertEqual(bounds(POLICY, [(book(5, 20), book(4, 20))], 19), (80, 80, True))
        self.assertIsNone(bounds(POLICY, [(book(5, 20), book(4, 20))], 20))
        with self.assertRaises(ValueError):
            settle(POLICY, [(book(9), NO)])
        with self.assertRaises(ValueError):
            settle(POLICY, [(YES + (buy("s", 5, 1),), NO)])

    def test_valid_to_ambiguous_in_both_trials(self):
        before = [(NO, YES)]
        after = [(NO + (sell("new", 4, 1),), YES)]
        self.assertEqual(compared(POLICY, before), ("PASS", "PASS"))
        self.assertEqual(peaks(profile(POLICY.ticks, after[0][0]), 1), [4, 5, 6])
        self.assertEqual(compared(POLICY, after), ("VOID", "INDETERMINATE"))
        a = settle(POLICY, after)
        self.assertEqual(a.fees_future.total(), 0)
        self.assertEqual(a.returned_coin["new"], 1)
        self.assertEqual(a.returned_quote["new"], escrow(POLICY, after)[0]["new"])

    def test_rounding_and_fee_sensitivity(self):
        for bps in (1, 5, 10, 25):
            r = Trial((1, 2), (ROUND,), 1, Fraction(bps, 10000), 10**12, "up")
            self.assertEqual(r.charge(1, 10_000 * 10**6), bps * 10**6)
            self.assertEqual(r.charge(1, 1), 1)
            self.assertEqual(int(r.rate * 1), 0)
            for lots in range(1, 101):
                self.assertGreaterEqual(lots * r.charge(1, 1), r.charge(1, lots))

    def test_small_losing_order_under_each_rounding_experiment(self):
        books = [(YES, NO + (sell("x", 4, 2),))]
        for mode, expected_charge in [("up", 1), ("down", 0)]:
            cfg = Trial(POLICY.ticks, POLICY.schedule, 1, POLICY.rate, POLICY.scale, mode)
            r = settle(cfg, books)
            self.assertEqual(r.outcome, "PASS")
            self.assertEqual(r.returned_coin["x"], 2)
            self.assertEqual(r.fees_future["x"], expected_charge)

    def test_direction_agreement_does_not_determine_a_payment(self):
        plateau = (buy("b", 7, 1), sell("s", 5, 1))
        winners = peaks(profile(POLICY.ticks, plateau), 1)
        self.assertEqual(winners, [5, 6, 7])
        self.assertTrue(all(p > 4 for p in winners))
        self.assertEqual({p * profile(POLICY.ticks, plateau)[p] for p in winners}, {5, 6, 7})
