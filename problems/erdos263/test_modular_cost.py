"""Differential checks against exhaustive denominator and multiplier choices."""
from itertools import product
from math import gcd, prod
import unittest

from modular_cost import (JOINT, LIFT, audit, disjoint, escape, minimum, pinned_step,
                          profiles, replay, residue_count)


def exhaustive(inputs, heights, M, pins):
    """Enumerate residue paths with no elimination of the denominator."""
    best = None
    for z in product(range(M), repeat=len(heights)):
        if any(z[i] != r % M for i, r in pins.items()):
            continue
        if any(gcd(x, v, M) != 1 for x, v in zip(heights, z)):
            continue
        value = 1
        for i, b in enumerate(inputs):
            f = next((f for f in range(1, M+1)
                      if not (b*heights[i]-z[i]-f*heights[i+1]) % M
                      and not (b*z[i]-f*z[i+1]) % M), None)
            if f is None:
                break
            value *= f
        else:
            best = min(value, best) if best is not None else value
    return best


class CostTests(unittest.TestCase):
    def test_composite_paths(self):
        for M in (1, 2, 3, 4, 6, 8, 9):
            for word in product((1, 2, 3), repeat=3):
                for bs in [(2, 3), (6, 4), (5, 7)]:
                    for pins in ({}, {0: 2}, {1: 1}, {2: 3}, {0: 1, 1: 2, 2: 1}):
                        expected = exhaustive(bs, word, M, pins)
                        self.assertEqual(minimum(bs, word, M, pins), expected, (M, word, bs, pins))
                        if expected:
                            self.assertIsNone(minimum(bs, word, M, pins, expected-1))
                            self.assertEqual(minimum(bs, word, M, pins, expected), expected)

    def test_longer_paths(self):
        for word in product((1, 2), repeat=5):
            for pins in ({}, {0: 3, 3: 2}, {2: 1, 4: 2}):
                b = (3, 5, 8, 7)
                self.assertEqual(minimum(b, word, 4, pins), exhaustive(b, word, 4, pins))

    def test_crt(self):
        # A local 1/2 - 1/10 = 2/5 step has cancellation four.
        for M in (2, 3, 6, 8, JOINT):
            self.assertEqual(pinned_step(10, 1, 2, 2, 5, M), 1+3 % M)
        self.assertEqual(minimum([10], [1, 2], 6, {0: 2, 1: 5}), 4)
        self.assertEqual(pinned_step(10, 1, 2, 2, 5, 2), 2)
        self.assertEqual(pinned_step(10, 1, 2, 2, 5, 3), 1)
        # A real cancellation 2^16, larger than the squarefree modulus.
        p = 256
        args = (p*(p+1), 1, p, 1, p+1)
        self.assertEqual(pinned_step(*args, JOINT), p*p % JOINT)
        self.assertEqual(pinned_step(*args, LIFT), p*p)

    def test_exact_packing(self):
        offers = [(0, 3, 21), (0, 1, 3), (1, 2, 4), (2, 4, 6), (0, 4, 65), (3, 4, 2)]
        valid = []
        for flags in product((0, 1), repeat=len(offers)):
            S = [e for e, on in zip(offers, flags) if on]
            if all(sum(m <= i < n for m, n, _ in S) <= 1 for i in range(4)):
                valid.append(prod(w for _, _, w in S))
        value, picks = disjoint(4, offers)
        self.assertEqual(value, max(valid))
        self.assertEqual(prod(w for _, _, w in picks), value)
        self.assertEqual(disjoint(0, []), (1, ()))

    def test_invalid(self):
        self.assertEqual(minimum([], [1], 3), 1)
        self.assertIsNone(minimum([], [2], 4, {0: 2}))
        self.assertIsNone(minimum([1], [1, 1], 4, {0: 1, 1: 1}))
        for args in [([], [], 3), ([], [1], 0), ([], [1], 3, {2: 1})]:
            with self.assertRaises(ValueError):
                minimum(*args)
        with self.assertRaises(ValueError):
            disjoint(2, [(0, 3, 1)])

    def test_fixed_escape(self):
        previous = None
        for i, M, u, x, delta in escape(8000):
            self.assertEqual(gcd(u, x), 1)
            self.assertEqual(x-u, M)
            self.assertEqual(u % M, 1 % M)
            stride = M*x
            b = pow(2, 1 << i, stride)+delta
            self.assertEqual((b-1) % stride, 0)
            self.assertEqual(gcd(x, b*(b*u-x)), 1)
            if previous:
                P, y, d = previous
                self.assertEqual(y, u)
                self.assertEqual(M % P, 0)
                self.assertEqual((b*u-x) % P, 0)
                r = d*d+delta
                if i >= 7:
                    self.assertLess(i*x, r*u)
                    self.assertLessEqual((i*r*u).bit_length(), 1 << (i-1))
            previous = M, x, delta
        self.assertEqual(M % JOINT, 0)

    def test_real_scale(self):
        # Each step reduces locally. The proposed next denominator fails to link.
        samples = list(escape(11))
        inputs = [(1 << (1 << i))+d for i, _, _, _, d in samples]
        for j in range(1, len(samples)):
            i, M, u, x, d = samples[j]
            _, P, y, _, prev = samples[j-1]
            b, B = inputs[j-1:j+1]
            v, w = b*y-u, B*u-x
            self.assertEqual(pinned_step(b, y, v, u, w, P), 1)
            if i >= 7:
                self.assertNotEqual(b*v, w)
                self.assertEqual(B % b, prev**2+d)
                self.assertIsNone(minimum([b, B], [y, u, x], b, cap=i))

    def test_sieve(self):
        for M in range(1, 100):
            for T in range(10):
                self.assertLessEqual(residue_count(M, T), 2*T*T)

    def test_polynomial_scan(self):
        totals = list(profiles())
        self.assertEqual(sum(sum(row.values()) for _, _, row in totals), 2646)
        self.assertTrue(all(not row[None] for _, _, row in totals))

    def test_seeds(self):
        stats = replay(10, inspect=audit)
        self.assertEqual((stats['windows'], stats['intervals'], stats['alternative']), (41, 80, 1))
        self.assertEqual(stats['intervals'], stats['full_exact'])
        self.assertLessEqual(stats['packed_costly'], stats['windows'])
