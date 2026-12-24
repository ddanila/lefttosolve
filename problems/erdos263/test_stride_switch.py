"""Finite tests for coprime strides, period transfer and its hypotheses."""

import os
import unittest
from fractions import Fraction
from itertools import pairwise
from math import ceil, prod

from origin_signal import seeds
from plateau import alternating


def delta(x, s, r):
    for _ in range(r):
        x = [b - a for a, b in zip(x, x[s:])]
    return x


def coherent(row, s):
    return all(min(row[a::s]) >= 0 or max(row[a::s]) <= 0 for a in range(s))


class TestStride(unittest.TestCase):
    def test_long(self):
        full = os.getenv("ERDOS263_LONG") == "1"
        start, _, word = alternating(8192 if full else 256, 6)
        if full:
            self.assertEqual(start, 18)
        for n in (16, 64, 127) if full else (2, 3):
            for s in (2, 3, 6):
                w = word[n : 52 * n + 36 + 2 * n * s]
                row = delta(w, s, 2 * n)
                self.assertEqual(len(row), 51 * n + 36)
                self.assertEqual(coherent(row, s), s != 3)
                for j, v in enumerate(row):
                    self.assertEqual(v, (w[j] - w[j + s]) * 2 ** (2 * n - 1))

    def test_origins(self):
        cases = hits = 0
        for _, xs, bs in seeds():
            cases += 1
            q = xs[0] * bs[0] - xs[1]
            z = [Fraction(prod(bs[:i]), b) for i, b in enumerate(bs)]
            for s in (2, 3, 6):
                for r in range(1, (len(bs) - 1) // s + 1):
                    for i, x in enumerate(delta(z, s, r)):
                        j = (-1) ** r * delta(xs, s, r)[i]
                        self.assertEqual(ceil(q * (-1) ** r * x), j)
                        hits += 1
                        for p in (2, 3, 5, 7, 11, 13):
                            if r not in (1, p, p * p) or prod(bs[:i]) % p:
                                continue
                            self.assertEqual(
                                (j - (1 - prod(bs[i : i + r * s])) * xs[i]) % p, 0
                            )
        self.assertEqual(cases, 21)
        print("origins, stride comparisons", cases, hits)

    def test_window_geometry(self):
        for n in range(1, 151):
            m = (34 * n + 36) // 37
            for s in (2, 3):
                left = 22 * n
                right = 22 * n + 35 + 12 * (n - m) + (6 - s) * 2 * m
                self.assertGreaterEqual(left - 7 * m * s, m)
                self.assertLessEqual(right + 7 * m * s, 52 * m + 35)
                self.assertLessEqual(right + 9 * m * s, 64 * m + 35)
            self.assertLessEqual(22 * (n + 1) + 12, 22 * n + 36)
            self.assertLessEqual(22 * n + 21, 31 * m + 35)

    def test_switch_and_modes(self):
        for n in (3, 7, 15):
            for d in (1, 2, 3, 5, 6):
                x = [(i + 5) ** 4 + (i % d) for i in range(70 * n + 36)]
                for s in (2, 3, 6):
                    row = delta(x, s, 2 * n)[n : 52 * n + 36]
                    self.assertEqual(coherent(row, s), s % d == 0)
                    self.assertEqual(not any(row), s % d == 0)
            for s in (2, 3):
                x = [(i + 1) ** 4 + (i % s) for i in range(70 * n + 36)]
                # Different residues need not have the same sign.
                y = [(-1) ** (i % s) * (i + 1) ** (2 * n) for i in range(len(x))]
                self.assertTrue(coherent(delta(y, s, 2 * n), s))
                for r in (1, 2, 5, 2 * n):
                    d = delta(x, s, r)
                    for _ in range(r):
                        d = [sum(d[i : i + 6 : s]) for i in range(len(d) - (6 - s))]
                    self.assertEqual(d, delta(x, 6, r))
        # Local switches can be separated by untested gaps.
        modes = []
        # A single word switches at 400, outside the first sampled window.
        word = [i**4 + i % (2 if i < 400 else 3) for i in range(58 * 400 + 36)]
        for n in (4, 400):
            for l in (2, 3):
                # Six consecutive starts represent all phases once the
                # quartic has vanished. Compute the actual order, 2*n.
                v = delta(word[n : n + 6 + 2 * n * l], l, 2 * n)
                modes.append(coherent(v * 6, l))
        self.assertEqual(modes, [True, False, False, True])

    def test_geometric(self):
        p = 1009
        a = next(
            x for x in range(2, p) if all(pow(x, k, p) != 1 for k in range(1, p - 1))
        )
        x = [i**4 - i**4 % p + pow(a, i, p) for i in range(1200)]
        for n in (4, 8, 16):
            for s in (2, 3, 6):
                row = delta(x, s, 2 * n)[n : 52 * n + 36]
                self.assertTrue(
                    all(
                        v % p == pow(a, n + j, p) * pow(1 - pow(a, s, p), 2 * n, p) % p
                        for j, v in enumerate(row)
                    )
                )
                self.assertFalse(coherent(row, s))

    def test_retained(self):
        for s in (1, 2, 3, 6):
            p = 101
            # Choose a nonresidue shift separately for each residue.
            shifts = [
                next(c for c in range(1 + a, p) if pow(-c, (p - 1) // 2, p) == p - 1)
                for a in range(s)
            ]
            x = [(i * i + shifts[i % s]) % p for i in range(2 * p * s + 2)]
            b = [v * pow(u, -1, p) % p for u, v in pairwise(x)]
            self.assertTrue(all(b[i] == b[i + p * s] for i in range(p * s)))
            self.assertEqual(prod(b[: p * s]) % p, 1)
            b[0] = 2 * b[0] % p
            self.assertNotEqual(prod(b[: p * s]) % p, 1)

    def test_prime_loss(self):
        for s in (2, 3):
            p = 101
            for n in (2, 4, 10):
                for j in (22 * n, 31 * n + 35):
                    x = [p + 1] * (j + 1) + [p] * (60 * n + 36 - j)
                    row = delta(x, s, 2 * n)
                    self.assertEqual(row[j] % p, 1)
                    self.assertFalse(coherent(row[n : 52 * n + 36], s))

    def test_period_five(self):
        w = [353, 349, 353, 337, 349]
        starts = {337: [162, 39], 349: [136, 72, 136, 72], 353: [84, 124, 84, 124]}
        x = w * 3
        for p, values in starts.items():
            first = 0
            for j, t in zip(
                [j for j in range(1, 11) if x[j] == p], values, strict=True
            ):
                for i in range(first, j):
                    u, v, z = x[i : i + 3]
                    self.assertNotEqual((2 * u * t - v) % p, 0)
                    num = u * t * t - v * t + z
                    if i + 1 == j:
                        self.assertEqual(num % p, 0)
                    else:
                        t = num * pow(v, -1, p) % p
                first = j
        for n in (4, 8, 16):
            word = w * (12 * n + 9)
            x = word[: 58 * n + 36]
            from moving_phase import check, crt

            seed = crt(x)
            self.assertIsNotNone(seed)
            check(x, seed, 15)
            for s in (2, 3):
                row = delta(x, s, 2 * n)[n : 52 * n + 36]
                self.assertFalse(coherent(row, s))
