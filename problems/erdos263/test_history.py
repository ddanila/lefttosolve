"""Backward and residue controls independent of the Lean replay."""
from math import gcd, prod
import unittest

from frontier import (advance, anchored_scan, band, histories, predecessors, scan, square_ok,
                      successors)
from test_reduced import block, step


class HistoryTests(unittest.TestCase):
    def test_direct_division(self):
        for n in (3, 4):
            lo, hi = band(1 << (1 << (n-1)))
            for x in range(7, 24):
                # Include integral predecessors as well as neighboring failures.
                for h in range(lo, hi+1):
                    for r in range(x-2, x+3):
                        for D in (h*(h*r-x), h*(h*r-x)+1):
                            expected = set()
                            for b in range(lo, hi+1):
                                u, rem = divmod(D+b*x, b*b)
                                if not rem and b > 2*x and x in successors(u):
                                    expected.add((b, u, D//b))
                            self.assertEqual(set(predecessors(n, D, x)), expected)

    def test_survivor(self):
        x = 72139
        self.assertFalse(list(predecessors(4, 9*x-10, 9)))
        for i in range(9, 16):
            x = advance(x, i, i+1, i+2)
            lo, hi = band(1 << (1 << (i-4)))
            self.assertTrue(lo <= x <= hi)

    def test_counts(self):
        counts, branches, failures = scan(4, 8, 1)
        self.assertEqual([counts[i, 1] for i in range(3)], [159, 16, 0])
        self.assertEqual(branches, {0: 294771, 1: 159})
        self.assertEqual(sum(failures.values()), 294930)
        self.assertFalse(scan(3, 1, 1)[0][0, 1])

    def test_multiple_predecessors(self):
        # The sharpness family from Reduced.md, without an observation cap.
        y = 126
        D = 2*(2*y+1)*(y+1)*(y+2)
        self.assertEqual(set(predecessors(4, D, y-1)),
                         {(256, 126, 32131), (253, 129, 32512)})

    def test_anchored(self):
        levels, paths, forward = anchored_scan(5, 7)
        self.assertEqual(levels, {0: 1753195, 1: 196119})
        self.assertEqual(paths, {1: 196119})
        self.assertEqual([forward[i] for i in range(8)],
                         [196119, 18857, 2194, 252, 76, 9, 2, 0])
        levels, paths, forward = anchored_scan(6, 6)
        self.assertEqual(levels, {0: 10207855, 1: 972850, 2: 88136})
        self.assertEqual(paths, {1: 88136})
        self.assertEqual([forward[i] for i in range(7)],
                         [88136, 8411, 842, 197, 24, 5, 0])

    def test_free_grid(self):
        states = list(block(8, 6, 129, 4, 2))
        u, v, _, _ = states[-1]
        anchor = (states[0][1], 129)
        self.assertEqual(v, anchor[0]*prod(s[2] for s in states[:-1]))
        self.assertEqual(list(histories(13, v, u, 5, anchor)),
                         [tuple((b, x, d) for x, d, b, _ in states[-2::-1])])
        self.assertFalse(list(histories(13, v, u, 5, (anchor[0]+1, 129))))
        for x, d, b, _ in states:
            self.assertEqual(gcd(b, d), 1)
            self.assertEqual(step(x, d, b), (x+4, b*d, 1))
            self.assertTrue(square_ok(x, x+4, x+8))

    def test_signed_and_nonunit(self):
        for p in range(1, 33):
            for d in range(-5, 6):
                for e in range(-5, 6):
                    roots = [x for x in range(p) if advance(x, p-d, p, p+e) is not None]
                    self.assertEqual(square_ok(p-d, p, p+e), bool(roots))
                    for x in roots:
                        self.assertEqual(gcd(e, p), gcd(d*x*x, p))
                        if p % 8 == 0 and x % 2:
                            self.assertEqual((e-d) % 8, 0)

    def test_reduced_losses(self):
        # Dropping the next loss would predict 2 ≡ 1 modulo 3.
        # 4*2-5=3, then 14*3-20=22, reduced by 2.
        self.assertEqual(step(2, 5, 4), (3, 20, 1))
        self.assertEqual(step(3, 20, 14), (11, 140, 2))
        self.assertEqual((22-3-4**2*(3-2)) % 3, 0)
        self.assertNotEqual((11-3-4**2*(3-2)) % 3, 0)


if __name__ == '__main__':
    unittest.main()
