"""End-to-end research traces. Every experiment names its ceiling treatment."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from itertools import product
import unittest

from auction import (Batch, Evidence, Trial, compared, escrow, improvement,
                     peer_plan, settle_low_trial, settle_unique_trial)
from escrows import Clock, Hold, Session
from test_auction import buy, sell, book


KEY = ("realm", "proposal", 11)
CLOCK = Clock(0, 32, 5, 80)
RULE = Trial(tuple(range(1, 14)), (Batch(80, 100, 2),), 1, Fraction(1, 100), 10**12, "up")


def record(session, pair, index=0):
    cash, stock, _ = escrow(session.trial, session.books + (pair,))
    slot = session.start + sum(r.slots for r in session.trial.schedule[:index])
    session.record(session.key, index, slot, pair, cash, stock)


def approve(pair, *, mode, cfg=RULE):
    hold = Hold(KEY, CLOCK, 0, 200, 100, 100, cfg, cfg, ceiling_case=mode)
    proposal = Session(KEY, cfg, 0, 80, 100)
    record(proposal, pair)
    hold.finish(80, proposal)
    hold.schedule(KEY, 95)
    return hold


def conclude(hold, pair):
    v = hold.start_veto(KEY, 96)
    record(v, pair)
    return hold.finish_veto(176, KEY)


def prices(a, b):
    return book(a), book(b)


class RelativeVetoTests(unittest.TestCase):
    def test_weak_equal_strong_and_quantity(self):
        for yes, expected in [(10, False), (11, False), (12, False), (13, True)]:
            h = approve(prices(6, 5), mode="strict")
            self.assertEqual(h.approval, Evidence(6 * RULE.scale, 5 * RULE.scale,
                                                 RULE.ticks, RULE.scale))
            # Different residual supplies distinguish the chosen settlement leg.
            pair = (book(yes) + (sell("revoke", yes, 2),),
                    book(10) + (sell("keep", 10, 3),))
            r = conclude(h, pair)
            self.assertEqual(h.revoked, expected)
            self.assertEqual(r.outcome, "PASS" if expected else "FAIL")
            self.assertEqual((r.spent, r.burned), (26, 2) if expected else (30, 3))
            self.assertEqual(r.returned_coin["keep"], 3 if expected else 0)
            self.assertEqual(r.returned_coin["revoke"], 0 if expected else 2)
            self.assertGreater(r.fees_future["revoke"], 0)
            self.assertGreater(r.fees_future["keep"], 0)
            self.assertEqual(h.veto, 100 - r.spent)
            self.assertEqual(h.free, 100)
            h.expire(h.deadline)
            self.assertEqual(h.free + r.spent, 200)

    def test_priority_charges_the_previous_free_invalidation(self):
        high = (buy("b", 6, 1), buy("c", 4, 1), sell("s", 6, 1))
        before = (high, book(5))
        after = (high + (sell("extra", 4, 1),), book(5))
        self.assertEqual(compared(RULE, [after]), ("VOID", "INDETERMINATE"))
        prior = approve(prices(11, 10), mode="strict")
        self.assertEqual(conclude(prior, before).outcome, "PASS")
        h = approve(prices(11, 10), mode="strict")
        r = conclude(h, after)
        self.assertEqual(r.outcome, "FAIL")
        self.assertEqual(r.evidence.yes, 4 * RULE.scale)
        self.assertEqual(r.evidence.no, 5 * RULE.scale)
        self.assertEqual(r.returned_coin["extra"], 1)
        self.assertEqual(r.fees_future["extra"], 1)
        self.assertFalse(h.revoked)
        cash, stock, _ = escrow(RULE, [after])
        old = settle_unique_trial(RULE, [after], cash, stock, 100)
        self.assertEqual((old.outcome, old.fees_future.total()), ("VOID", 0))

    def test_low_tick_is_symmetric_and_prices_the_actual_payment(self):
        plateau = (buy("b", 7, 1), sell("s", 5, 2))
        for pair, result in [((plateau, book(4)), "PASS"), ((book(4), plateau), "FAIL")]:
            cash, stock, _ = escrow(RULE, [pair])
            r = settle_low_trial(RULE, [pair], cash, stock, 100,
                                 original=None, ceiling_case="strict")
            self.assertEqual((r.outcome, r.spent, r.burned), (result, 5, 1))
            self.assertEqual(r.returned_quote["s"], cash["s"] + 10 - r.fees_future["s"])
        self.assertEqual(peer_plan(RULE, RULE.schedule[0], plateau, priority="low").price, 5)

    def test_ceiling_is_two_explicit_counterfactuals(self):
        for mode in ("strict", "match-ceiling"):
            h = approve(prices(13, 1), mode=mode)
            r = conclude(h, prices(13, 1))
            self.assertEqual(h.revoked, mode == "match-ceiling")
            self.assertEqual(r.outcome, "FAIL" if mode == "strict" else "PASS")
            for first, second in [((12, 1), (12, 1)), ((13, 1), (12, 1))]:
                h = approve(prices(*first), mode=mode)
                self.assertEqual(conclude(h, prices(*second)).outcome, "FAIL")

    def test_approval_is_bound_and_absent_depth_remains_void(self):
        h = approve(prices(6, 5), mode="strict")
        with self.assertRaises(AttributeError):
            h.approval = Evidence(2, 1, RULE.ticks, 1)
        v = h.start_veto(KEY, 96)
        record(v, ((sell("x", 5, 7),), book(5)))
        r = h.finish_veto(176, KEY)
        self.assertEqual((r.outcome, r.fees_future.total(), r.spent), ("VOID", 0, 0))
        self.assertEqual((r.returned_quote, r.returned_coin), (v.cash, v.stock))
        self.assertFalse(h.revoked)
        self.assertEqual(h.veto, 100)
        h.expire(224)
        self.assertEqual(h.free, 200)

    def test_precommit_and_rejected_order_do_not_alter_history(self):
        for invalid in [replace(RULE, rounding="down"), replace(RULE, rate=Fraction(0)),
                        replace(RULE, ticks=(1, 2, 3))]:
            with self.assertRaises(ValueError):
                Hold(KEY, CLOCK, 0, 200, 100, 100, RULE, invalid, ceiling_case="strict")
        with self.assertRaises(ValueError):
            approve(prices(6, 5), mode="implicit")
        cfg = replace(RULE, schedule=(Batch(20, 50, 2), Batch(60, 50, 2)))
        h = Hold(KEY, CLOCK, 0, 200, 100, 100, cfg, cfg, ceiling_case="strict")
        s = Session(KEY, cfg, 0, 80, 100)
        record(s, prices(9, 5))
        record(s, prices(5, 5), 1)
        h.finish(80, s)
        self.assertEqual((h.approval.yes, h.approval.no), (6 * RULE.scale, 5 * RULE.scale))
        v = h.start_veto(KEY, 81)
        record(v, prices(13, 10))
        snapshot = (v.books, v.cash.copy(), v.stock.copy())
        with self.assertRaises(ValueError):
            v.record(v.key, 1, 101, prices(12, 10), Counter(), Counter())
        self.assertEqual((v.books, v.cash, v.stock), snapshot)
        record(v, prices(12, 10), 1)
        self.assertEqual(h.finish_veto(161, KEY).outcome, "PASS")

    def test_fixed_grid_all_pairs(self):
        ticks = tuple(range(1, 9))
        cases = weak = equal = strong = exceptional = 0
        for p, f, v, k in product(ticks, repeat=4):
            if p <= f:
                continue
            cases += 1
            original, veto = Evidence(3*p, 3*f, ticks, 3), Evidence(7*v, 7*k, ticks, 7)
            strict = improvement(original, veto, ceiling_case="strict")
            cap = improvement(original, veto, ceiling_case="match-ceiling")
            self.assertEqual(strict, Fraction(v, v+k) > Fraction(p, p+f))
            self.assertEqual(cap != strict, (p, f, v, k) == (8, 1, 8, 1))
            weak += int(v > k and v*f < p*k)
            equal += int(v*f == p*k)
            strong += int(strict)
            exceptional += int(cap != strict)
        print(f"Veto pairs: {cases} approved-original cases, {weak} weaker wins, "
              f"{equal} equal ratios, {strong} stronger, {exceptional} ceiling difference")
