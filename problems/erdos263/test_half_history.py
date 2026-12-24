from math import isqrt
import unittest
from half_history import build, horizon, explicit, census
from frontier import band


class TestHalfHistory(unittest.TestCase):
    def test_histories(self):
        for n, bits in [(48, 5250), (56, 6594), (64, 8066)]:
            y, t = build(n)
            self.assertEqual(horizon(n, y, t), (1 << n)//(n+3))
            self.assertEqual(explicit(n, y, t, 64)[0], bits)
            with self.assertRaises(AssertionError):
                horizon(n, y, [0]+t[1:])

    def test_square_changes(self):
        y, t = build(48, mixed=True)
        self.assertTrue(all(isqrt(x)**2 != x for x in y))
        self.assertEqual(explicit(48, y, t, 64)[0], 5250)

    def test_random(self):
        for seed in range(264, 269):
            y, t = build(48, seed)
            explicit(48, y, t, 13)

    def test_first_edges(self):
        y, t = build(48)
        k = 6
        bits, target = explicit(48, y, t, k)
        self.assertGreater(bits, 1000)
        self.assertGreater(target, 0)
        with self.assertRaises(AssertionError):
            horizon(48, y[:-1]+[y[-2]], t)

    def test_census(self):
        rows = census(4, 8)
        self.assertEqual([key for key, row in rows.items() if row[7]], [(10, 20)])
        self.assertEqual(sum(row[8] for row in rows.values()), 0)
        for key, row in census(3, 1).items():
            self.assertEqual(row[1], 0)
            lo, hi = band(256)
            expected = sum((x*b-y).bit_length() == key[1]
                           for x, y in [(7, 8), (8, 7)] if 7*x <= 8*y <= 9*x
                           for b in range(lo, hi+1))
            self.assertEqual(row[0], expected)
