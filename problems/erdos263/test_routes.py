"""Exact controls for expansion, lifting, prefix memory and record credit."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm
import unittest

from frontier import advance, band, candidates, classes, direct, evaluate, lifted
from test_reduced import block


def credit(values, B, cap):
    peak, total = values[0], 0
    for u, v in zip(values, values[1:]):
        gain = max(0, min(cap, v)-min(cap, peak))
        total += min(gain, max(0, v-u-B))
        peak = max(peak, v)
    return total


def big_gain(values, C):
    peak, total = values[0], 0
    for u, v in zip(values, values[1:]):
        if v-u > C:
            total += max(0, min(values[-1], v)-peak)
        peak = max(peak, v)
    return total


class RouteTests(unittest.TestCase):
    def test_expansion(self):
        for u in range(8, 24):
            for p in (u-1, u+1):
                word = (u, p, p+1)
                starts = list(candidates(3, word))
                for x, z in zip(starts, starts[1:]):
                    y, w = evaluate(x, word), evaluate(z, word)
                    self.assertGreaterEqual(2*abs(w-y), 3*256*abs(z-x))

    def test_reduced_modulus(self):
        for word in product(range(1, 6), repeat=4):
            residues, M = classes(word)
            for x in range(-M, 2*M):
                self.assertEqual(evaluate(x, word) is not None, x % M in residues)
        self.assertEqual(classes((20, 22, 24))[1], 11)

    def test_inverse_interval(self):
        for word in product(range(7, 12), repeat=4):
            if any(not 7*x <= 8*y <= 9*x for x, y in zip(word, word[1:])):
                continue
            valid = []
            lo, hi = band(256)
            for x in range(lo, hi+1):
                y = advance(x, *word[:3])
                if y is None or not 7*256**2 <= 8*y <= 9*256**2:
                    continue
                z = advance(y, *word[1:])
                if z is not None and 7*256**4 <= 8*z <= 9*256**4:
                    valid.append(x)
            self.assertEqual(sorted(candidates(3, word)), valid)

    def test_all_words(self):
        for n, expected in [(3, [65, 0]), (4, [294930, 36519, 4683, 715, 92, 29, 3, 1, 0])]:
            result = lifted(n, len(expected)-1)
            self.assertEqual(result, direct(n, len(expected)-1))
            self.assertEqual([result[k] for k in range(len(expected))], expected)
        self.assertEqual(list(candidates(4, tuple(range(9, 18)))), [72139])

    def test_cap_and_recovery(self):
        values = [10, 5, 12, 9, 11, 50]
        self.assertEqual(credit(values, 3, 18), 8)
        self.assertEqual(credit(values, 3, 12), 2)
        self.assertEqual(big_gain(values, 3), 40)
        self.assertEqual(big_gain([10, 5, 12, 9, 11], 3), 1)
        self.assertEqual(big_gain([10, 5, 12, 9, 11], 7), 0)

    def test_record_progression(self):
        # Positions 0,1 mod 5 prevent a jump <= 2 across height 2 mod 5.
        for values in product(range(11), repeat=4):
            if any(x < y and x % 5 in (0, 1) and y-x <= 2
                   for x, y in zip(values, values[1:])):
                continue
            S = 5*((values[0]+4)//5)
            for cap in (4, 8, 11):
                self.assertLessEqual(min(cap, max(values)), S+2+5*credit(values, 2, cap))

    def test_joint_windows(self):
        for n, k, M, jump in [(8, 6, 2, 2), (10, 5, 6, 6), (10, 4, 30, 30)]:
            U = 33*jump+1
            self.assertLessEqual(U+jump, 2**n)
            data = list(block(n, k+1, U, jump, multiple=M))
            start = data[0][1]
            self.assertEqual(start % M, 0)
            obs = tuple(U+i*jump for i in range(k+2))
            L = start
            W = []
            for i, (u, v, b, a) in enumerate(data):
                self.assertEqual(u, obs[i])
                self.assertEqual(L, v)
                self.assertEqual(gcd(b, L), 1)
                self.assertEqual(b % M, 1)
                self.assertTrue(7*a <= 8*b <= 9*a)
                self.assertEqual(b*u, v+obs[i+1])
                W.append(Fraction(L, b))
                L = lcm(L, b)
            self.assertEqual(evaluate(data[0][2], obs), data[-1][2])
            self.assertEqual(big_gain(W, jump-1), W[-1]-W[0])

    def test_prime_memory(self):
        # The unique 7-step survivor has no extension from any past
        # product divisible by 2, 3, 5 or 7.
        for p in (2, 3, 5, 7):
            j = next(i for i in range(p) if (9+i) % p == 0)
            self.assertNotEqual((10+j) % p, 0)
        # Every nonzero constant step hits zero within one period.
        for p in (2, 3, 5, 7):
            for d in range(1, p):
                for x in range(p):
                    self.assertIn(0, {(x+i*d) % p for i in range(p)})


if __name__ == '__main__':
    unittest.main()
