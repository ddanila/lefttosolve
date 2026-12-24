"""Exact controls for critical order, overlapping windows and modular transport."""

import os
import unittest
from fractions import Fraction
from itertools import product
from math import ceil, comb, factorial, isqrt, lcm

from origin_signal import seeds
from plateau import alternating


def mixed(xs, lags):
    for lag in lags:
        xs = [x - y for x, y in zip(xs, xs[lag:])]
    return xs


class Critical(unittest.TestCase):
    def test_origins(self):
        counts = [0] * 4
        for _, xs, bs in seeds():
            counts[0] += 1
            q = bs[0] * xs[0] - xs[1]
            p = ell = 1
            z, err, prefix, rep = [], [], [], []
            for i, b in enumerate(bs):
                prefix.append(p)
                rep.append(p // ell)
                z.append(Fraction(p, b))
                err.append(Fraction(xs[i + 1], b))
                p *= b
                ell = lcm(ell, b)
            for lags in (
                (1,),
                (2,),
                (1, 1),
                (2, 1),
                (1, 2),
                (1, 1, 1),
                (2, 2),
                (1,) * 4,
            ):
                dx, dz, dr = (mixed(v, lags) for v in (xs, z, err))
                for i in range(len(dz)):
                    counts[1] += 1
                    self.assertEqual(dx[i], ceil(q * dz[i]))
                    self.assertEqual(dx[i] % rep[i], 0)
                    self.assertEqual(q * dz[i] + dr[i], dx[i])
                    if i + 2 < len(err):
                        self.assertLessEqual(
                            abs(dr[i] - err[i] + lags.count(1) * err[i + 1]),
                            len(lags) ** 2 * err[i + 2],
                        )
                    if i + 3 < len(err):
                        m = lags.count(1)
                        coefficient = comb(m, 2) - lags.count(2)
                        residual = (
                            dr[i] - err[i] + m * err[i + 1] - coefficient * err[i + 2]
                        )
                        self.assertLessEqual(abs(residual), len(lags) ** 3 * err[i + 3])
                    if len(set(lags)) == 1:
                        for prime in (2, 3, 5, 7, 11, 13):
                            if len(lags) not in (1, prime, prime**2):
                                continue
                            j = i + sum(lags)
                            self.assertEqual((dx[i] - xs[i] + xs[j]) % prime, 0)
                            if prefix[i] % prime == 0:
                                counts[2] += 1
                                stride = (
                                    prefix[j] // prefix[i]
                                    if j < len(prefix)
                                    else p // prefix[i]
                                )
                                self.assertEqual(
                                    (dx[i] - (1 - stride) * xs[i]) % prime, 0
                                )
                    if dx[i] == 0:
                        counts[3] += 1
                        self.assertLess(dz[i], 0)
        self.assertEqual(counts, [21, 674, 426, 194])
        print("origins, operators, retained congruences, zero differences", counts)

    def test_transition(self):
        # R_j = a^(-2^j). Bound the tail from j=3 by twice its first term.
        for a in (16, 256, 2**32, 2**256):
            for r in (a // 2, a, a + 1, 2 * a):
                main = 1 - Fraction(r, a) + Fraction(comb(r, 2), a**3)
                error = Fraction(2 * comb(r, 3), a**7)
                self.assertLess(Fraction(r, a**8), Fraction(1, 2))
                self.assertGreater(abs(main), error)
                self.assertEqual(main > 0, r <= a)
                if r in (a, a + 1):
                    # R_1 = a^-2 and main measures D R / R_0.
                    self.assertLessEqual(
                        abs(a * main - (a - r + Fraction(1, 2))) + a * error,
                        Fraction(1, a),
                    )
        # Exact adjacent recurrence for a finite remainder and arbitrary integer part.
        r = [Fraction(1, 16 ** (2**j)) for j in range(10)]
        x = [i * i + (-1) ** i for i in range(10)]
        z = [a - b for a, b in zip(x, r)]
        for n in range(1, 8):
            for lags in product((1, 2), repeat=n):
                if sum(lags) >= len(r):
                    continue
                dr = mixed(r, lags)[0]
                self.assertLessEqual(
                    abs(dr - r[0] + lags.count(1) * r[1]), n * n * r[2]
                )
                self.assertEqual(ceil(mixed(z, lags)[0]), mixed(x, lags)[0])

    def test_windows(self):
        for n in (1, 2, 4, 8, 16):
            values = [(i * i + 3 * i) % 13 - 6 for i in range(16 * n + 1)]
            a = mixed(values, [1] * (2 * n))
            for _ in range(2 * n):
                a = [sum(a[i : i + 8]) for i in range(len(a) - 7)]
            self.assertEqual(a, mixed(values, [8] * (2 * n)))
            point = [0] * (14 * n + 1)
            point[7 * n] = 1
            for _ in range(2 * n):
                point = [sum(point[i : i + 8]) for i in range(len(point) - 7)]
            self.assertGreaterEqual(point[0], 8**n)

    def test_negative_newton(self):
        # Pascal gives the shifted coefficients 1/(k+r)!.
        # At the far endpoint the sign is still positive on small windows.
        for n in (64, 128, 256):
            r = 2 * n
            self.assertGreater(2 ** (15 * n + 9 + r), factorial(r))
        for n in (512, 1024, 2048):
            r = 2 * n
            i = 15 * n + 9
            # 1/(k+r)! <= 1/(r! (r+1)^k), uniformly up to the endpoint.
            self.assertLess(
                (r + 2) ** i * 2 ** (i + r + 1), factorial(r) * (r + 1) ** i
            )
            # Stride two, with oscillatory amplitude equal to the first difference.
            self.assertLess(
                2 ** (r + 2 + n) * 4**r * (r + 2) ** (n + r),
                3**r * factorial(r) * (r + 1) ** (n + r),
            )

    def test_collision_obstruction(self):
        for n in (128, 256, 512):
            p = next(
                t
                for t in range(n + 2, 2 * n)
                if all(t % k for k in range(2, isqrt(t) + 1))
            )
            a = next(
                t
                for t in range(2, p)
                if pow(t, p - 1, p) == 1
                and all(pow(t, l, p) != 1 for l in range(1, p - 1))
            )
            x = [i**3 - i**3 % p + pow(a, i, p) for i in range(n, 2 * n)]
            self.assertLess((n + 1) * (n * max(x) + 1) ** 2, 2 ** (n - 1))
            self.assertTrue(all(pow(a, l, p) != 1 for l in range(1, n)))
            for lags in ((1,) * 32, (3, 6, 9, 17), (n - 1,)):
                d = mixed(x, lags)
                self.assertTrue(all(y % p for y in d))

    def test_alternating(self):
        length = 8192 if os.getenv("ERDOS263_LONG") == "1" else 256
        start, _, word = alternating(length, 6)
        if length == 8192:
            self.assertEqual(start, 18)
        for n in (32, 128, 480) if length == 8192 else (12,):
            # For alternating heights the r-th signed difference is
            # 2^(r-1) times the first, and every even lag kills the mode.
            w = word[n : 17 * n + 10]
            self.assertEqual(len(w), 16 * n + 10)
            self.assertEqual(mixed(w, [2]), [0] * (len(w) - 2))
            for r in (n.bit_length(), isqrt(n), n, 2 * n, 3**4, 5**3):
                exact = [
                    sum((-1) ** k * comb(r, k) * w[i + k] for k in range(r + 1))
                    for i in (0, 1)
                ]
                self.assertEqual(exact[0], (w[0] - w[1]) * 2 ** (r - 1))
                self.assertEqual(exact[1], -exact[0])
