import unittest
from fractions import Fraction
from math import gcd

from origin_signal import (alternating, census, compressed, continuation, corrected,
                           lift, observe, replay, residue)


class FixedOrigin(unittest.TestCase):
    def test_exact(self):
        self.assertEqual(census(), dict(steps=79, negative=35, origins=21, zero=9,
                                        **{'gcd gain': 4, 'different signs': 3, 'repeated': 2}))

    def test_repeated_drop(self):
        b = (1 << 4096)+1961397396
        w, step, why = replay(12, b, 3661, 3660, 6)
        self.assertEqual((step, why), (-1008, 'height'))
        inputs = lift(w, b)
        self.assertEqual(gcd(*inputs[:2]), 2)
        rows = list(observe(w, inputs))
        self.assertEqual([r[:3] for r in rows], [(23, 1, 1), (220, 1, 4), (-832, 2, 8)])
        paid = (b*w[0]-w[1])*rows[-1][-1]
        self.assertLess(Fraction(1663, 4), paid)
        self.assertLess(paid, 416)

    def test_zero_third(self):
        # The previous sign can be negative even though the third difference
        # vanishes. The corrected sign is strictly positive in both directions.
        for n, b, x, y in [(5, 4141127173, 29, 28), (4, 72139, 9, 10)]:
            w, _, _ = replay(n, b, x, y, 5)
            inputs = lift(w, b)
            for i, row in enumerate(observe(w, inputs)):
                h, s = corrected(inputs[i:i+4])
                self.assertEqual(row[0], 0)
                self.assertGreater(h, 0)
                self.assertEqual(s > 0, x < y)

    def test_residue(self):
        n, seed, w = alternating(6, 3)
        a, t, d = seed
        b = (a << t)+d
        inputs = lift(w, b)
        for k, c in enumerate(inputs):
            self.assertEqual(residue(seed, w[:k+2]), c % w[k+1])
        prefix, why = continuation(n, seed, w, 2)
        word, _, reason = replay(n, b, *w[:2], 8)
        self.assertEqual((prefix, why), (list(word), reason))

    def test_single_seed(self):
        n, seed, w = alternating(256, 16)
        # One compressed input, chosen once. Extend from progressively
        # shorter prefixes and require agreement with the same trajectory.
        for k in (8, 32, 64, 128, 256):
            prefix, why = continuation(n, seed, w[:k+2], 0)
            self.assertEqual((prefix, why), (w[:k+2], 'limit'))
        self.assertEqual(continuation(n, seed, w[:10], 249), (w, 'height'))

    def test_different_seeds(self):
        for k, extra in [(8, 0), (16, 1), (32, 0), (64, 0), (128, 1), (256, 0)]:
            self.assertEqual(compressed(k, 16), (37, k-2, k//2-1, extra, 'height'))
