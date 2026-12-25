"""Exact controls for product transfer, sign masks, and finite CRT extensions."""

import unittest
from itertools import permutations
from math import comb, factorial, isqrt, prod

from moving_phase import check, crt
from origin_signal import seeds
from test_stride_switch import delta

S = (2, 3, 5, 7)


def cuts(h):
    a = 0
    out = []
    for j, x in enumerate(h):
        if a * x < 0:
            out.append(2 * j - 1)
        if x:
            a = x
    return out


def boxes(x, r):
    for _ in range(r):
        x = [sum(x[j : j + 8]) for j in range(len(x) - 7)]
    return x[0]


class FiniteTests(unittest.TestCase):
    def test_operator(self):
        for n in (1, 2, 6, 12):
            m = (5 * n + 5) // 6
            w = sum(S)
            for s in S:
                self.assertLessEqual(
                    8 * w * n + 10 * w + 2 * w * (n - m) + 2 * (w - s) * m,
                    12 * w * m + 10 * w,
                )
            x = [i**7 + isqrt(i) for i in range(2 * w * n + 10 * w + 1)]
            values = set()
            for order in permutations(S):
                y = x
                for s in order:
                    y = delta(y, s, 2 * n)
                values.add(tuple(y))
            self.assertEqual(len(values), 1)
            self.assertTrue(any(y))

    def test_mask(self):
        self.assertEqual(cuts([0, -3, 0, 0, 5, 0, -1]), [7, 11])
        for n in (1, 3, 8, 12):
            for d in (1, 2, 3, 6, 12):
                g = [
                    comb(i, 2 * n + d - 1) - 3 * comb(i, 2 * n) + i % 2 * (d == 1)
                    for i in range(16 * n + 1)
                ]
                h = delta(g, 1, 2 * n)
                cs = cuts(h)
                masked = [prod(2 * j - c for c in cs) * x for j, x in enumerate(h)]
                self.assertTrue(min(masked) >= 0 or max(masked) <= 0)
                k = len(cs)
                self.assertLessEqual(
                    factorial(k), 2**k * abs(prod(14 * n - c for c in cs))
                )
                if k <= 2 * n:
                    self.assertLessEqual(
                        abs(boxes(masked, 2 * n)),
                        4**n * (48 * n) ** k * max(map(abs, g)),
                    )
                p, q = (boxes([max(0, t * x) for x in h], 2 * n) for t in (1, -1))
                self.assertEqual(p - q, delta(g, 8, 2 * n)[0])
                self.assertLessEqual(
                    8**n * abs(h[7 * n]), min(p, q) + 4**n * max(map(abs, g))
                )

    def test_periods(self):
        for d in (2, 3, 5, 6, 7, 11):
            for s in (*S, 6, 11):
                n = 64
                g = [(s * i + 1) ** 4 + (s * i) % d for i in range(16 * n + 1)]
                h = delta(g, 1, 2 * n)
                self.assertEqual(not any(h), s % d == 0)
                if any(h):
                    self.assertGreater(32 * len(cuts(h)), n)
        x = [i % 2 + i % 3 for i in range(500)]
        self.assertFalse(any(delta(delta(x, 2, 1), 3, 1)))
        for s in (2, 3):
            self.assertTrue(any(delta(x, s, 20)))

    def test_sparse_and_geometric(self):
        n = 128
        for s in S:
            g = [
                (s * i + 1) ** 3 + int(isqrt(s * i) ** 2 == s * i)
                for i in range(16 * n + 1)
            ]
            self.assertLess(max(g), 2 ** (n // 2))
            self.assertGreater(32 * len(cuts(delta(g, 1, 2 * n))), n)
        x = [comb(i, 2 * n) for i in range(16 * n + 1)]
        self.assertEqual(set(delta(x, 1, 2 * n)), {1})
        self.assertGreater(max(x), 2 ** (n // 2))
        for n in (6, 12, 24):
            for m in range(5 * n // 6, n + 1):
                self.assertLessEqual(8 * n + 2 * (n - m) + 2 * m, 12 * m)
            self.assertGreater(
                8 * n + 2 * (n - m + 1) + 2 * (m - 1), 12 * (5 * n // 6 - 1)
            )

    def test_shared_center(self):
        cases = hits = 0
        for _, xs, bs in seeds():
            cases += 1
            for j in range(len(xs) - 1):
                for p in (2, 3, 5, 7, 11, 13):
                    if prod(bs[:j]) % p or not xs[j] % p or xs[j + 1] % p:
                        continue
                    self.assertTrue(all(x % p == 0 for x in xs[j + 1 :]))
                    for s in S:
                        for r in range(1, (len(xs) - 1 - j) // s + 1):
                            self.assertEqual(
                                (delta(xs, s, r)[j] - (-1) ** r * xs[j]) % p, 0
                            )
                            hits += 1
        self.assertEqual(cases, 21)
        self.assertGreater(hits, 0)

    def test_precision(self):
        periods = {
            16: [349, 353, 337, 349, 337, 349, 337, 349, 337, 349, 353],
            32: [773, 757, 773, 769, 757, 773, 757, 773, 757, 773, 757],
            64: [1709, 1721, 1709, 1697, 1721, 1697, 1709, 1721, 1709, 1697, 1721],
            128: [3049, 3041, 3049, 3041, 3049, 3041, 3049, 3061, 3041, 3049, 3041],
        }
        for d, w in periods.items():
            x = w * 18 + w[:2]
            check(x, crt(x), 15, precision=d)
            for s in S:
                self.assertTrue(any(delta(x, s, 20)))
            self.assertFalse(any(delta(x, 11, 1)))
