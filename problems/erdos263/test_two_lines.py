"""Exact finite checks of the CRT switch, independent of the Lean proof."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest


def first_intercept(factors):
    """Choose r+i divisible by factors[i]."""
    modulus = prod(factors)
    r = 0
    for i, d in enumerate(factors):
        q = modulus // d
        r -= i * q * pow(q, -1, d)
    return r % modulus


class TestTwoLines(unittest.TestCase):
    def test_persistent_divisor(self):
        for factors in [(8, 9, 25, 49), (7, 11, 13, 17, 19, 23)]:
            width = len(factors)
            modulus = prod(factors)
            r = first_intercept(factors)
            for n, multiplier, i in product([1, 2, 10**80], [1, 99], range(width)):
                # Schedule the first collision as late as desired.
                slope = multiplier * modulus
                x = r + (n - 1) * slope + i
                d = factors[i]
                self.assertEqual(x % d, 0)
                for delay in [0, 1, 10**90]:
                    second = modulus + 1 + (n + delay - 1) * slope
                    for j in range(width):
                        self.assertNotEqual((second + j) % d, 0)

    def test_crossing_edges(self):
        # z = distance below the line, h = increment minus slope.
        # The observed integer minus the interval start is 2B-z-h+R.
        observations = set()
        for b in [1, 2, 5]:
            for z, h, error in product(range(1, 8*b+1), range(1, 8*b+1), range(9)):
                if z > h:
                    continue
                x = 2*b + Fraction(error-z-h, 8)
                self.assertTrue(0 <= x <= 2*b+1)
                if x.denominator == 1:
                    observations.add((b, int(x)))
            self.assertIn((b, 0), observations)
            self.assertIn((b, 2*b), observations)

    def test_controls(self):
        # Reusing the first intercept or taking d too small loses avoidance.
        factors = (8, 9, 25, 49)
        r = first_intercept(factors)
        self.assertEqual((r + 2) % factors[2], 0)
        self.assertEqual((1 + 3) % 4, 0)
        # One unit of slope error can destroy the second residue at late n.
        d = factors[0]
        self.assertEqual((1 + (d - 1) * (prod(factors) + 1)) % d, 0)


if __name__ == "__main__":
    unittest.main()
