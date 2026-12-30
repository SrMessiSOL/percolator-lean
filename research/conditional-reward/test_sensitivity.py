"""Finite checks of peer-book deletion certificates. All inputs are fixtures."""
import unittest
from fractions import Fraction
from itertools import product

from auction import Batch, Order, Trial, bounds, compared, envelope, peaks, profile, quote, peer_plan


TICKS = (1, 2, 3)
BUCKETS = tuple(product((True, False), TICKS))


def book(counts):
    # One lot per owner. Within a side and limit, relabeling equal lots
    # cannot change a depth profile, so enumerate each deletion count once.
    return tuple(Order(f"{buy}:{limit}:{i}", buy, limit, 1)
                 for (buy, limit), n in zip(BUCKETS, counts) for i in range(n))


def reductions(counts, cap):
    for removed in product(*(range(n + 1) for n in counts)):
        k = sum(removed)
        if k <= cap:
            yield k, book(tuple(n - d for n, d in zip(counts, removed)))


class SensitivityTests(unittest.TestCase):
    def test_all_small_books(self):
        # No protocol fills. A nonzero test rate checks the accounting of
        # eligible orders without assigning a value to the decision itself.
        batch = Batch(1, 0, 0)
        trial = Trial(TICKS, (batch,), 1, Fraction(1, 100), 1, "up")
        books = cases = depth = stable = changes = 0
        crossed = altered = tied = 0
        for counts in product(range(3), repeat=len(BUCKETS)):
            books += 1
            original = book(counts)
            scores = profile(TICKS, original)
            top = max(scores.values())
            old = peaks(scores, trial.minimum)
            plan = quote(trial, batch, original)
            low = peer_plan(trial, batch, original, priority="low")
            for k, kept in reductions(counts, 3):
                cases += 1
                reduced = profile(TICKS, kept)
                for p in TICKS:
                    self.assertLessEqual(reduced[p], scores[p])
                    self.assertGreaterEqual(reduced[p], scores[p] - k)
                # Even a zero-volume tie has mathematical maximizers. It
                # never counts as a price observation at positive minimum.
                near = [p for p in TICKS if scores[p] >= top - k]
                for p in peaks(reduced, 0):
                    self.assertIn(p, near)

                new = peaks(reduced, trial.minimum)
                # Start with kept and put the removed orders back.
                # Any existing valid book must still clear at the fixed low tick.
                if new:
                    crossed += 1
                    self.assertIsNotNone(low)
                    self.assertEqual(low.price, min(old))
                    if low.price != min(new):
                        altered += 1
                        tied += int(len(new) > 1 or len(old) > 1)
                        self.assertGreater(scores[low.price], reduced[low.price])
                        added = [o for o in original if o not in kept]
                        self.assertGreater(sum(low.fees[o.owner] for o in added), 0)
                box = envelope(scores, k, trial.minimum)
                if top - k < trial.minimum:
                    self.assertIsNone(box)
                else:
                    depth += 1
                    self.assertTrue(new)
                    self.assertEqual(box, (min(near), max(near), len(near) == 1))
                    self.assertGreaterEqual(max(reduced.values()), top - k)
                    if box[2]:
                        stable += 1
                        self.assertEqual(new, [box[0]])
                        self.assertEqual(old, new)

                # Test even changes for which the depth guard was inconclusive.
                if len(old) == len(new) == 1 and old != new:
                    changes += 1
                    p = old[0]
                    loss = scores[p] - reduced[p]
                    self.assertGreater(loss, 0)
                    eligible = [o for o in original if o not in kept and o.accepts(p)]
                    self.assertGreaterEqual(sum(o.lots for o in eligible), loss)
                    self.assertIsNotNone(plan)
                    matched = sum((plan.buys if o.buy else plan.sells)[o.owner]
                                  for o in eligible)
                    self.assertGreaterEqual(matched, loss)
                    self.assertGreater(sum(plan.fees[o.owner] for o in eligible), 0)

        self.assertEqual((books, cases), (729, 19143))
        self.assertGreater(tied, 0)
        self.assertEqual(changes + tied, altered)
        print(f"Low tick: {crossed} previously deep books, 0 lost, {altered} price changes "
              f"with a positive fee, {tied} involving ties")
        self.assertGreater(changes, 0)
        self.assertGreater(stable, 0)
        print(f"Peer sensitivity: {books} books, {cases} deletion profiles (0-3 lots), "
              f"{depth} depth certificates, {stable} singleton certificates, "
              f"{changes} unique price changes with eligible matched lots")

    def test_weighted_pair(self):
        # Slot weights sum to the scale, so compared() preserves exact sums.
        trial = Trial(TICKS, (Batch(2, 0, 0), Batch(5, 0, 0)), 1, Fraction(0), 7, "up")
        # First batch: 2 vs 3. Second batch: [2, 3] vs 1 after ≤1 deletion
        # per book. The strict sign survives even though uniqueness may not.
        counts = ((0, 3, 0, 0, 3, 0), (0, 0, 3, 0, 0, 3),
                  (0, 0, 3, 0, 2, 1), (3, 0, 0, 3, 0, 0))
        a, b, c, d = map(book, counts)
        pairs = ((a, b), (c, d))
        self.assertEqual(bounds(trial, pairs, 1), (3, 8, False))
        self.assertEqual(bounds(trial, ((b, a), (d, c)), 1), (-8, -3, False))
        self.assertIsNone(bounds(trial, pairs, 3))

        observed = set()
        cases = selections = 0
        for books in product(*([kept for _, kept in reductions(x, 1)] for x in counts)):
            cases += 1
            choices = [peaks(profile(TICKS, x), trial.minimum) for x in books]
            self.assertTrue(all(choices))
            unique = all(len(x) == 1 for x in choices)
            a, b, c, d = books
            self.assertEqual(compared(trial, ((a, b), (c, d))),
                             ("PASS" if unique else "VOID", "PASS"))
            self.assertEqual(compared(trial, ((b, a), (d, c))),
                             ("FAIL" if unique else "VOID", "FAIL"))
            for p, f, q, g in product(*choices):
                selections += 1
                observed.add(2 * (p - f) + 5 * (q - g))
        self.assertEqual(observed, {3, 8})
        self.assertEqual((cases, selections), (108, 162))
        print(f"Weighted sensitivity: {cases} paired deletion profiles, "
              f"{selections} maximizing price combinations, exact gap range [3, 8]")


if __name__ == "__main__":
    unittest.main()
