"""Regression cases for the finite arithmetic behind Growth.md."""
from math import gcd
import unittest

from growth import TARGETS, audit, barriers, grids, windows
from quantitative import inspect_seed
from test_reduced import step


class GrowthTests(unittest.TestCase):
    def test_seed_matters(self):
        self.assertEqual(step(1, 6, 10), (1, 15, 4))
        self.assertEqual(audit(1, 6, [10])['early exceptions'], 1)
        self.assertEqual(gcd(6, 10)**2, 4)

    def test_product_cutoff(self):
        self.assertEqual(list(barriers(2**9*3*7, 41)), [2, 6])
        self.assertEqual(list(barriers(2**9*3*7, 42)), [2, 6, 42])
        self.assertEqual(list(barriers(11*17, -1)), [])

    def test_reversal(self):
        v = (2**32-29)*9-10
        rows = inspect_seed(5, 9, v, 8, 6)
        self.assertEqual([r[2] for r in rows], [10, 9])
        self.assertEqual(audit(9, v, [r[0] for r in rows])['reversals'], 1)
        self.assertFalse(windows(v, rows))

    def test_repeated_loss(self):
        # A rational finite trajectory outside the dyadic band.
        self.assertEqual(audit(1, 6, [10, 18, 96])['losses'], 3)

    def test_grid(self):
        counts = grids()
        for t in TARGETS:
            self.assertEqual(counts[str(t)], 8)
        self.assertEqual(counts['depth 8'], 8)
        self.assertEqual(counts['barriers'], 196)
        self.assertEqual(counts['acquired'], 97)
        self.assertEqual(counts['K=2'], 28)

    def test_small_seeds(self):
        for u in range(1, 16):
            for v in range(u+1, 40):
                if gcd(u, v) == 1:
                    for b in range(v//u+1, v//u+5):
                        audit(u, v, [b])


if __name__ == '__main__':
    unittest.main()
