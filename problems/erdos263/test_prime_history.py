"""Independent controls for history costs, survivors and the shifting barrier."""
from fractions import Fraction
from itertools import product
from math import prod
import unittest

from gap_decode import decode
from prime_history import audit, barrier, check, history, replay, window
from test_reduced import block


def full_history(inputs, end):
    total = sum((Fraction(1, b) for b in inputs), end)
    rows = history(total.numerator, total.denominator, inputs)
    assert (rows[-1].u, rows[-1].v) == (end.numerator, end.denominator)
    return rows


def valuation(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


class HistoryTests(unittest.TestCase):
    def test_multiplicities(self):
        for inputs in product((2, 3, 4, 6, 8, 9, 12, 25), repeat=3):
            rows = full_history(inputs, Fraction(2, 15))
            for m in range(4):
                for n in range(m, 4):
                    w = window(inputs, rows, m, n)
                    for p in (2, 3, 5):
                        low = min(valuation(s.v, p) for s in rows[m:n+1])
                        self.assertEqual(valuation(w.common, p), low)
                        paid = valuation(rows[m].cancellation, p)+valuation(rows[m].v, p)-low
                        self.assertEqual(valuation(w.charge, p), paid)
                        for b, c in zip(inputs, w.cores):
                            self.assertEqual(valuation(c, p), max(0, valuation(b, p)-paid))

    def test_return_is_charged(self):
        inputs = [2, 2, 2]
        rows = full_history(inputs, Fraction(1, 3))
        self.assertEqual([s.v for s in rows], [6, 3, 6, 3])
        self.assertEqual(window(inputs, rows, 0, 2).lost, 2)
        self.assertEqual(rows[1].cancellation, 4)
        self.assertGreater(audit(inputs, rows)['reentry'], 0)

    def test_crt_vs_enumeration(self):
        for mods in [(2,), (4, 9), (3, 5, 7), (8, 9, 5)]:
            P = prod(mods)
            for s in range(P+1):
                want = next(t for t in range(s, s+P)
                            if all((t+i) % d == 0 for i, d in enumerate(mods)))
                self.assertEqual(barrier(s, mods), (want, P))
        with self.assertRaises(ValueError):
            barrier(3, (6, 9))

    def test_real_excursions(self):
        # A nonmonotone path with a large upward jump and surviving old factors.
        inputs = [3, 7, 9, 83, 1600]
        rows = history(3, 5, inputs)
        self.assertEqual([s.u for s in rows], [3, 4, 13, 4, 17, 211])
        for m in (1, 2, 3):
            w = window(inputs, rows, m, len(inputs))
            for d in w.cores:
                if d > 1:
                    check(rows, m, len(inputs), [d])
        self.assertGreater(audit(inputs, rows)['with_excess'], 0)

    def test_dyadic_prefix_vs_restart(self):
        for N, length, U in [(6, 3, 9), (7, 5, 17), (8, 8, 33)]:
            grid = list(block(N, length+1, U, 1))
            prefix = [1 << (1 << j) for j in range(N)]
            path = [b for _, _, b, _ in grid[:length]]
            start = Fraction(U, grid[0][1])
            actual = full_history(prefix, start)
            total = Fraction(actual[0].u, actual[0].v)
            rows = history(total.numerator, total.denominator, prefix+path)
            fresh = history(U, grid[0][1], path)
            self.assertEqual(rows[N].v, fresh[0].v)
            self.assertEqual(rows[N].v % 2, 1)
            self.assertEqual(rows[0].v % rows[N].v, 0)
            self.assertEqual(rows[N].cancellation % prod(prefix), 0)
            self.assertEqual(fresh[0].cancellation, 1)
            w = window(prefix+path, rows, N, N+length)
            self.assertEqual(w.lost, 1)
            self.assertEqual(w.cores, (1,)*N)
            self.assertEqual(rows[-1].u-U, length)
            for j in range(length):
                s = decode(N+j, path[j], grid[j+1][2])
                self.assertEqual(s.tail(path[j]), (rows[N+j].u, rows[N+j].v))

    def test_invalid(self):
        for u, v, inputs in [(2, 4, []), (1, 2, [2]), (1, 3, [0])]:
            with self.assertRaises(ValueError):
                history(u, v, inputs)
        with self.assertRaises(ValueError):
            window([], history(1, 3, []), 0, 1)

    def test_replay(self):
        stats = replay(10)
        self.assertEqual((stats['windows'], stats['offset_zero'], stats['restarted']), (41, 19, 22))
        self.assertEqual((stats['intervals'], stats['loss'], stats['reentry']), (80, 12, 1))
        self.assertEqual((stats['certificates'], stats['alternative']), (17, 1))
