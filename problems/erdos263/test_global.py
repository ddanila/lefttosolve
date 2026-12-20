"""Exact controls for local reconstruction, overlap, costs, and escape."""
from fractions import Fraction
from math import gcd
import unittest

from search_orbit import centered, scan
from test_reduced import block
from triples import audit, decode, predict


def exhaustive(b, c):
    candidates = set()
    for p in range(1, (b+1)//2):
        for u in range(1, (b+c)*p//(b*b)+1):
            t = (b+c)*p-b*b*u
            if not (0 < t < 2*p and 2*t < c):
                continue
            for s in range(1, 2*t):
                if t < 2*s < 3*t and (s+c*c*p) % t == 0:
                    d = (s+c*c*p)//t-c
                    if d > 0:
                        candidates.add(d)
    return candidates


class GlobalTests(unittest.TestCase):
    def test_exhaustive(self):
        for b in range(1, 42):
            for c in range(1, 151):
                d = predict(b, c)
                self.assertEqual(exhaustive(b, c), set() if d is None else {d})

    def test_tie(self):
        self.assertEqual(decode(7, 59), (4, 3, 2))
        self.assertIsNone(predict(7, 59))

    def test_adversarial(self):
        for args in [(6, 8, 7, 1), (7, 10, 19, 3), (7, 9, 13, 2)]:
            data = list(block(*args))
            bs = [x[2] for x in data]
            self.assertEqual(audit(bs), (None, 1))
            for i, (u, v, b, _) in enumerate(data[:-1]):
                self.assertEqual(decode(b, bs[i+1])[:2], (u, b*u-v))
            for i in range(2, len(bs)):
                for change in (-1, 1):
                    altered = bs.copy()
                    altered[i] += change
                    self.assertEqual(audit(altered)[0], i-2)

    def test_overlapping_cost(self):
        u, v = 73, 6167
        bs, costs, states = [], [], []
        for _ in range(7):
            states.append((u, v))
            b, (u, v, g) = centered(u, v)
            bs.append(b)
            costs.append(g)
        self.assertEqual(costs[:4], [1, 1, 7, 16])
        self.assertEqual(audit(bs), (None, 112))
        for (u, v), b, c, g in zip(states, bs, bs[1:], costs):
            x, p, _ = decode(b, c)
            self.assertEqual((x, p), (u, b*u-v))
            self.assertEqual(g, gcd(p, b*b))

    def test_windows(self):
        u, v = 73, 6167
        D, J, bs = [v], [u], []
        for _ in range(7):
            b, (u, v, _) = centered(u, v)
            bs.append(b)
            J.append(b*J[-1]-D[-1])
            D.append(D[-1]*b)
        for i, (b, c) in enumerate(zip(bs, bs[1:])):
            self.assertEqual(c*(b*J[i]-D[i])-D[i+1], J[i+2])
            W = 1
            for m in range(i, len(bs)):
                W *= bs[m]
                self.assertEqual((W*J[i]-J[m+1]) % D[i], 0)

    def test_escape_height(self):
        directions = set()
        for u in range(2, 20):
            for v in range(12*u, 20*u):
                if gcd(u, v) != 1:
                    continue
                a, z = u, v
                bs = []
                for _ in range(7):
                    b, (a, z, _) = centered(a, z)
                    bs.append(b)
                if decode(*bs[:2]) is None:
                    continue
                direction = 1 if bs[0] >= 16 else -1
                scale = 16
                for k, (b, c) in enumerate(zip(bs, bs[1:])):
                    scale *= scale
                    if direction*(c-b*b) < 0:
                        break
                    if scale < 2*c and c < 2*scale:
                        directions.add(direction)
                        self.assertLess(2**k, 3*u)
        self.assertEqual(directions, {-1, 1})

    def test_separation(self):
        for b in range(8, 48):
            for u, p in ((1, 1), (3, 2), (4, 3)):
                c = b*b*u//p-b+2
                state = decode(b, c)
                if not state:
                    continue
                d = 4*b
                e = d*d-b*4+1
                self.assertEqual(decode(d, e), (1, 1, 1))
                if 2*state[1] <= b:
                    self.assertGreater(abs(Fraction(c, b*b)-Fraction(e, d*d)), Fraction(1, 4*b))

    def test_scan(self):
        for i, depth in enumerate([11, 10, 7, 3, 0]):
            counts, longest = scan(512, 16, i)
            self.assertEqual(sum(counts.values()), 79851)
            self.assertNotIn('undecided', counts)
            self.assertEqual(longest[0], depth)


if __name__ == '__main__':
    unittest.main()
