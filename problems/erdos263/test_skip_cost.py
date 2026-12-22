"""Independent checks for periodic crossings, overlap and modular failure."""
from fractions import Fraction
from itertools import product
from math import gcd, prod
import unittest

from prime_history import barrier, history, replay
from skip_cost import (audit_cost, crossings, families, first_failure, path, primes, quadratics,
                       sharing, walk)


def brute(values, p, closed=False):
    """Enumerate both residues in every local equation, without division."""
    out = set()
    for start in range(p):
        current = {start}
        for x, y in zip(values, values[1:]):
            current = {c*z % p for z in current for c in range(p)
                       if (x % p or z)
                       and (c*x-z-y) % p == 0}
        if closed:
            if start in current:
                out.add(start)
        else:
            out.update(current)
    return out


class SkipTests(unittest.TestCase):
    def test_exact_crossings(self):
        for ds in ((2,), (3,), (2, 3), (3, 5), (4, 9), (2, 3, 5)):
            R = prod(ds)
            t, _ = barrier(1, ds)
            for x in range(1, R+1):
                for y in range(1, 3*R+2):
                    if any((u-t) % R < len(ds) for u in (x, y)):
                        continue
                    actual = sum((h-t) % R == 0 for h in range(x+1, y+1))
                    self.assertEqual(crossings([x, y], ds)[1], actual)

    def test_tight_cost(self):
        for k in (1, 2, 7, 99):
            self.assertEqual(crossings([1, 1+2*k], (2,)), (2, k, k, 2*k-1))
        self.assertEqual(crossings([1, 101, 1, 101], (2,))[1], 100)
        with self.assertRaises(ValueError):
            crossings([1, 2], (2,))
        with self.assertRaises(ValueError):
            crossings([], (2,))

    def test_larger_period_and_loss(self):
        def bound(p):
            R, _, s, _ = crossings([1, 5, 1, 5], (p,))
            return R*(1+s)
        self.assertEqual((bound(2), bound(3)), (10, 9))
        # The entering prime two would forbid both unit steps together.
        rows = history(1, 2, [10, 4])
        self.assertEqual([x.u for x in rows], [1, 2, 3])
        self.assertEqual(sharing(rows, [(0, 2)]), (2, 2, 1))
        self.assertEqual(rows[-1].cancellation, 4)

    def test_reentry_and_overlap(self):
        rows = history(1, 2, [3, 7, 43])
        self.assertEqual(sharing(rows, []), (1, 1, 0))
        self.assertEqual(sharing(rows, [(0, 0)]), (1, 1, 0))
        rows = history(11, 6, [2, 2, 2])
        self.assertEqual(sharing(rows, [(0, 1), (0, 2)]), (4, 4, 2))
        self.assertEqual(sharing(rows, [(0, 1), (1, 2)]), (2, 2, 1))
        with self.assertRaises(ValueError):
            sharing(rows, [(3, 4)])

    def test_intervals(self):
        inputs = [2, 3, 4, 5, 6, 8, 9, 12, 14, 21]
        x = sum((Fraction(1, b) for b in inputs), Fraction(2, 15))
        rows = history(x.numerator, x.denominator, inputs)
        for label, spans in families(rows):
            _, _, W = sharing(rows, spans)
            self.assertEqual(W, max(sum(m <= i < n for m, n in spans)
                                    for i in range(len(inputs))), label)

    def test_walk_oracle(self):
        for p in [2, 3, 5]:
            for rest in product(range(p), repeat=p-1):
                w = (0,)+rest
                vals = w+(0,)
                self.assertEqual(path(vals, p), brute(vals, p))
                self.assertEqual(walk(w, p), bool(brute(vals, p, True)))

    def test_modular_examples(self):
        ps = primes(31)
        self.assertEqual(first_failure(lambda n: n*n+n+1, ps), 3)
        self.assertEqual(first_failure(lambda n: n*n+n-1, ps), 11)
        self.assertFalse(path([8, 7, 8, 0, 5], 11))
        self.assertTrue(path([8, 0, 5], 11))
        self.assertIsNone(first_failure(lambda n: n+1, ps))
        with self.assertRaises(ValueError):
            walk([1, 0], 2)

    def test_monic_family(self):
        result = quadratics()
        self.assertEqual(len(result), 402)
        self.assertNotIn(None, result.values())
        for (a, c) in result:
            if a == 0:
                x, d = 2*c, 4*c+1
            else:
                x, d = -1, c
            values = [i*i+a*i+c for i in (x, x+1)]
            self.assertEqual(gcd(*values), abs(d))
            if abs(d) == 1:
                self.assertIn((a, c), [(0, 0), (1, 1), (1, -1)])

    def test_scalar_escape(self):
        # Prime inputs congruent to 2 mod 5 never hit n^2+n-1.
        heights = [n*n+n-1 for n in range(1, 200)]
        ps = [p for p in primes(500) if p % 5 == 2]
        for x, y, z in zip(heights, heights[1:], heights[2:]):
            self.assertEqual(gcd(x, y), 1)
            self.assertEqual((x*z+4) % y, 0)
        self.assertTrue(all(gcd(x, prod(ps)) == 1 for x in heights))
        for K in range(1, len(ps)+1):
            crossings(heights, ps[:K])

    def test_census(self):
        stats = replay(10, inspect=audit_cost)
        self.assertEqual((stats['windows'], stats['intervals'], stats['certificates']),
                         (41, 80, 17))
        self.assertEqual((stats['reentry'], stats['alternative']), (1, 1))
