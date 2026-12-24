import itertools
from fractions import Fraction
from math import gcd
import unittest

from cubic_monic import possible, verify
from cubic_prime import sides
from cubic_sieve import backward, certificate, depressed, forward, invariant, primes, value


class SieveTests(unittest.TestCase):
    def test_invariant(self):
        for row in itertools.product(range(1, 5), range(-4, 5), range(-4, 5), range(-4, 5)):
            a, b, c, d = row
            u, v = depressed(row)
            self.assertEqual(invariant(row), a**4*((u+1)**2*(4*u+1)+27*v*v))
            for t in (-3, 1):
                shifted = a, b+3*a*t, c+2*b*t+3*a*t*t, value(row, t)
                self.assertEqual(invariant(row), invariant(shifted))

    def test_bad_leading(self):
        for p in (5, 7, 11):
            for row in itertools.product(range(p), repeat=4):
                if not any(row[:2]):
                    continue
                self.assertEqual(invariant(row) % p == 0,
                                 any(value(row, i) % p == value(row, i+1) % p == 0
                                     for i in range(p)))

    def test_three(self):
        for a, h, k, d in itertools.product(range(9), range(3), range(3), range(9)):
            if a*d % 3:
                self.assertIn(invariant((a, 3*h, 3*k-a, d)) % 81, (27, 54))

    def test_words(self):
        for p in (3, 5):
            for data in itertools.product(range(1, p), repeat=4):
                word = [*data, 0, 1]
                self.assertEqual(bool(backward(word, p)), bool(forward(word, p)))

    def test_six(self):
        self.assertEqual(certificate((1, -15, -4, -4), primes(7)), ('backward', 7, 4, 6))

    def test_third(self):
        for row in [(4, -21, 32, -13), (16, -24, -7, 8), (16, -12, -16, 5),
                    (32, 0, -38, 1)]:
            self.assertEqual(depressed(row), (Fraction(-19, 16), Fraction(1, 32)))
            self.assertIsNone(certificate(row, primes(5), 2))
            self.assertEqual(certificate(row, primes(5))[1::2], (5, 3))

    def test_graph(self):
        for m in (4, 5, 8):
            left, right = sides(m, 6 % m)
            feasible = {s[:3] for s in left & right}
            for b, c, d in itertools.product(range(m), repeat=3):
                row = (1, b, c, d)
                triple = (d, (1+b+c) % m, (6+2*b) % m)
                cop = all(gcd(value(row, i), value(row, i+1), m) == 1 for i in range(m))
                self.assertEqual(possible(row, m), cop and triple in feasible)

    def test_curves(self):
        self.assertEqual([r for r, _ in verify()], [27, -27])
