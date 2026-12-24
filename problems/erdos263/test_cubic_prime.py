import unittest
from itertools import product
from math import gcd

from cubic_prime import (backward, controls, edges, height, join, period,
                         roots, scan, sides)


class CubicTests(unittest.TestCase):
    def test_singular_and_regular_rows(self):
        for m in (2, 3, 4, 5, 6):
            for x, d, e, b, a in product(range(m), repeat=5):
                y, f = (x+d) % m, (d+e) % m
                expected = {(y, f, (e+a) % m, c) for c in range(m)
                            if (x*b*b+y+f-(b+c)*y) % m == 0}
                self.assertEqual(set(edges((x, d, e, b), a, m)), expected)

    def test_small_primes(self):
        for m in (2, 3, 4, 8, 9):
            for a in range(m):
                left, right = sides(m, a)
                self.assertEqual(bool(left & right), a % gcd(m, 6) == 0)
        # Ordinary polynomial evaluation after clearing 6 would lose this.
        self.assertEqual(roots((1, 0, 0, 1), 2), [3])
        self.assertEqual(roots((1, 0, 0, 1), 3), [6, 7, 8])

    def test_periods(self):
        for m in range(2, 31):
            for i in range(-9, 10):
                for j in range(4):
                    c = [int(k == j) for k in range(4)]
                    self.assertEqual((height(*c, i+period(m))-height(*c, i)) % m, 0)

    def test_discriminant(self):
        for p in (5, 7, 11, 13, 17):
            squares = {i*i % p for i in range(1, p)}
            for a, b in product(range(p), repeat=2):
                if not roots((b, a+1, 6, 6), p):
                    self.assertIn((-4*a**3-27*b*b) % p, squares)
        # Square discriminant alone also admits a split polynomial.
        self.assertEqual(roots((0, 0, 6, 6), 7), [0, 1, 6])

    def test_two_steps(self):
        c = (-7, -11, 6, 6)
        self.assertEqual(backward(c, 7, 0, 1), {1, 6})
        self.assertFalse(backward(c, 7, 0, 2))

    def test_joins(self):
        self.assertEqual(join(5, 1, 2), (29, 22))
        self.assertEqual(join(7, 1, 2), (75, 56))

    def test_blind_spot(self):
        for m in (2, 3, 4, 5, 7, 9):
            s = (1, 0, 0, 1)
            self.assertIn(s, set(edges(s, m, m)))
            self.assertIn(s, set(edges(s, 2*m, m)))
            self.assertFalse(roots((1, 0, 0, 6*m), m))

    def test_origins(self):
        self.assertEqual(controls(), (21, 100, 256))

    def test_family(self):
        self.assertEqual(scan((2, 3, 4, 5, 7, 8, 9, 11, 13)),
                         ([522, 522, 522, 288, 122, 48, 32, 5, 1, 0], []))
