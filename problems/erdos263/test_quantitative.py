"""Exact boundary, recurrence, cancellation and free-grid controls."""
import unittest
from fractions import Fraction
from math import gcd

from frontier import square_ok
from quantitative import grid_start, horizon, inspect_seed, survey
from test_reduced import block, step


class QuantitativeTests(unittest.TestCase):
    def test_strict_power(self):
        for k, L in zip((8, 16, 32, 64, 128), (2, 5, 11, 22, 44)):
            self.assertEqual(horizon(k), L)
            R = Fraction(k+1, k)
            self.assertLess(R**(2*L), 2)
            self.assertGreaterEqual(R**(2*(L+1)), 2)
        self.assertEqual(horizon(1), 0)

    def test_longer(self):
        for k in (8, 16, 32, 64, 128):
            L = horizon(k, 4)
            self.assertIn(L, (2*horizon(k), 2*horizon(k)+1))
            R = Fraction(k+1, k)
            self.assertLess(R**L, 2)
            self.assertGreaterEqual(R**(L+1), 2)

    def test_cube_and_exception(self):
        # The prime 2 leaves the denominator of 1/6. A prior 2 matters.
        self.assertEqual(step(2, 3, 2), (1, 6, 1))
        x, y, g = step(1, 6, 10)
        self.assertEqual((x, y), (1, 15))
        self.assertEqual(g*gcd(2, 10), 2**3)
        self.assertEqual(g*gcd(1, 10), 2**2)

    def test_losses(self):
        a = inspect_seed(8, 8, ((1 << 256)-24)*8-9, 8, 6)
        self.assertEqual([r[1:5] for r in a], [(8, 9, 1, 1), (9, 5, 2, 2)])
        self.assertFalse(square_ok(8, 9, 5))
        self.assertTrue(square_ok(8, 9, 10))
        self.assertLess(a[-1][-1], 8**2)

    def test_invalid(self):
        for x in ((8, 0, 3, 8, 2), (8, 2, 4, 8, 3), (3, 7, 5, 0, 1)):
            with self.assertRaises(ValueError):
                inspect_seed(*x)

    def test_grid_size(self):
        for k, n in zip((8, 16, 32, 64, 128), (8, 8, 8, 9, 10)):
            self.assertEqual(grid_start(k, horizon(k, 4)+1), n)

    def test_free_grid(self):
        for k in (8, 16, 32, 64, 128):
            u = 4*k+1
            grid = list(block(8, 6, u, 1))
            rows = inspect_seed(8, u, grid[0][1], k, 6)
            self.assertEqual(len(rows), 6)
            for i, (b, x, y, g, f, H) in enumerate(rows):
                self.assertEqual((b, x, y), (grid[i][2], u+i, u+i+1))
                self.assertEqual((g, f, H), (1, 1, y*y))

    def test_reversal(self):
        for p in range(2, 65):
            for d in range(1, p):
                if gcd(d, p) == 1:
                    roots = any((x*x+1) % p == 0 for x in range(p))
                    self.assertEqual(square_ok(p-d, p, p-d), roots)
                    if p % 4 in (0, 3):
                        self.assertFalse(roots)

    def test_seed_matrix(self):
        for k, longest, pairs, reversals in [(8, 3, 143, 29), (16, 4, 155, 22),
                (32, 4, 203, 24), (64, 4, 249, 22), (128, 5, 313, 22)]:
            counts, levels, signs = survey(k)
            self.assertEqual(sum(levels.values()), 130*k)
            self.assertEqual(max(levels), longest)
            self.assertEqual(sum(signs.values()), pairs)
            self.assertEqual(counts["reverse"], reversals)
            self.assertLess(counts["finite_low"], counts["seeds"])


if __name__ == '__main__':
    unittest.main()
