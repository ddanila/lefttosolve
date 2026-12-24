from itertools import product
from math import gcd
import unittest

from cubic_monic import possible
from cubic_sieve import invariant, primes, value
from nonmonic import (cases, divisors, factors, layers, profiles, reconstruct,
                      singular, targets, trace_rows)
from nonmonic_sieve import rejects


class Nonmonic(unittest.TestCase):
    def test_trace_divisors(self):
        for a in range(1, 5):
            s = a*a
            for u, t in product(range(-18, 19), repeat=2):
                n = 2*t+2*u+3*s
                w = t*t-u*u-4*s*u-3*s*s
                if n and w and w*w % (4*s*n) == 0:
                    r = w*w//(4*s*n)
                    if s*s+4*r:
                        self.assertIn(abs(n+s), divisors(16*s*s*abs(s*s+4*r)))
                        self.assertEqual(4*(n+s)*u, n*n-6*s*n-3*s*s-4*w)

    def test_reconstruct(self):
        for a, b, c, d in product(range(1, 6), range(3), range(-4, 5), range(-4, 5)):
            if gcd(a, b, c, d) != 1:
                continue
            u = 3*a*c-b*b
            x, y = -4*u-12*a*a, 8*b**3-36*a*b*c+108*a*a*d
            self.assertEqual(y*y, x**3+9*a*a*x*x+432*a*a*invariant((a,b,c,d)))
            self.assertIn((a,b,c,d), list(reconstruct(a, u, abs(y))))

    def test_recover_known_first_squares(self):
        for row in [(1, 0, -4, 2), (32, 0, -38, 1)]:
            a = row[0]
            self.assertIn(row, set(profiles(a, invariant(row), True)))
        self.assertIn((2, 1, -19, 17), set(profiles(2, -4)))
        self.assertTrue(all(invariant(row) == -64 for u, y in singular(4)
                            for row in reconstruct(4, u, y)))
        with self.assertRaises(AssertionError):
            list(trace_rows(2, -4))

    def test_two(self):
        for b, c, d in product(range(0, 8, 2), range(8), range(8)):
            row = (2, b, c, d)
            if gcd(*row) == 1 and possible(row, 8):
                self.assertEqual(invariant(row) % 8, 4)

    def test_valuations(self):
        for p in primes(31):
            for b, c, d in product(range(0, 4), range(6), range(1, 6)):
                if not (c % p or d % p):
                    continue
                r = invariant((p, b*p, c, d))
                self.assertTrue(r)
                k = 0
                while r % p == 0:
                    r //= p
                    k += 1
                if p == 3:
                    self.assertIn(k, (1, 3, 4, 5))
                else:
                    self.assertEqual(k, 1 if c % p else 2)

    def test_unbounded_valuation(self):
        for p, k in product(primes(31), (2, 5, 11)):
            h = p**k
            row = (p*p, p*p+2*p+h, p+1, 2*h)
            self.assertEqual(gcd(*row), 1)
            self.assertEqual(invariant(row) % p**(k+2), (-4*p*h) % p**(k+2))
            b = 1+2*p
            for i in range(p*p):
                self.assertEqual((b*b*value(row, i)+value(row, i+2)
                                  -2*b*value(row, i+1)) % (p*p), 0)

    def test_ranges(self):
        self.assertEqual(len(targets()), 187)
        for a in targets():
            if all(e == 1 for e in factors(a).values()):
                self.assertEqual(set(layers(a)), set(cases(a, True)))
            if a % 2 and a % 3 == 0 and a % 5:
                self.assertEqual(list(cases(a)), [])

    def test_monic_crosscheck(self):
        self.assertTrue(rejects(1, 27, 1, [[0, 1, 108, 1]]))
        self.assertTrue(rejects(1, -27, 1, [[36, 1, 216, 1]]))
