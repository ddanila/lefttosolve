"""Finite tests for suffix minima, joint costs and failure of local inheritance."""
import unittest
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from dyadic import witnesses
from frequency import census, fixed_window, floors, growing, model, profile, switches
from retained import control


class FrequencyTests(unittest.TestCase):
    def test_telescope(self):
        for values in product(range(1, 7), repeat=5):
            stats = profile(values, (2, 3), 1)
            self.assertLessEqual(stats['exits'], stats['arrivals']+2)
            self.assertEqual(floors(values), [min(values[i:]) for i in range(5)])
            self.assertEqual(stats['refunded']+values[-1]-min(values),
                             sum(max(y-x, 0) for x, y in zip(values, values[1:])))

    def test_census(self):
        self.assertEqual(census(), dict(steps=60711, arrivals=5515, exits=1259,
                         simultaneous=13, large=139762, raw=255828, refunded=129116,
                         windows=31922, over_budget=60))

    def test_saved(self):
        for _, u, v, rows in witnesses():
            values = fixed_window(u, v, len(rows))
            self.assertEqual(values[:-1], [r['M']*r['u'] for r in rows])
            self.assertEqual(values[-1]*rows[-1]['f'], rows[-1]['M']*rows[-1]['g']*rows[-1]['x'])

    def test_growing(self):
        # The exact reduced recurrence would require consecutive coprime numerators.
        x, y, f, g = next(model(1600, 1601))
        self.assertEqual((x, y, f, g, gcd(x//2, y//2)), (1600, 1840, 1, 1, 40))
        for R, p in [(6, 3), (30, 5), (210, 7), (2310, 11)]:
            s = R**4
            self.assertEqual(prod(growing(s)), R//p)
            self.assertEqual(prod(growing(s+1)), R)
            self.assertEqual(gcd(s+1, R//p), gcd(s+1, R))
        for start in [100, 1295, 30**4-1]:
            s = x0 = start
            M = gcd(s, prod(growing(s)))
            for x, y, f, g in model(start, start+10):
                active = growing(s)
                R = prod(active)
                self.assertEqual(x, x0)
                self.assertEqual(M, gcd(x, R))
                N = gcd(y, R)
                self.assertEqual(N*f, M*g)
                self.assertEqual(g*(y//N)*x, f*y*(x//M))
                self.assertEqual(f*f % g, 0)
                E = prod(switches(x, y, active))
                self.assertEqual(g, E**2)
                self.assertEqual((f*g) % E**3, 0)
                self.assertLessEqual(abs(Fraction(f*y, x)-1), Fraction(2*R, isqrt(s)))
                x0, M = y, N
                if f > 1:
                    s += 1
                    self.assertEqual(y, s)
            self.assertEqual(s, start+10)

    def test_restart(self):
        s = 1600
        edges = list(model(s, 2*s, (2, 3, 5)))
        values = [s]+[y for _, y, _, _ in edges]
        stats = profile(values, (2, 3, 5), 1)
        self.assertEqual(stats['large'], 0)
        self.assertGreaterEqual(stats['arrivals'], s//2)
        self.assertGreaterEqual(stats['raw'], s*s)
        peak = next(i for i, edge in enumerate(edges) if edge[2] > 1)
        self.assertGreater(profile(values[:peak+1], (2, 3, 5), 1)['large'], s//2)
        self.assertEqual(floors(values)[1], s+1)

    def test_clean(self):
        rows, _ = control(8, 6, 241, 29)
        values = [241]+[r['next_U'] for r in rows]
        self.assertEqual(profile(values, (), 28)['large'], 174)
        self.assertTrue(all(r['g'] == r['f'] == 1 for r in rows))

    def test_nested(self):
        values = [10, 30, 55, 32, 90, 12, 14]
        self.assertEqual(floors(values), [10, 12, 12, 12, 12, 12, 14])
        self.assertEqual(floors(values[:5]), [10, 30, 32, 32, 90])
        self.assertEqual(profile(values, (2, 3), 2)['large'], 0)
