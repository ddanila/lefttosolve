"""Finite models for signed transport, large last exits and guarded CRT."""
import unittest
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm

from dyadic import families, guards, order2, trace, witnesses


class DyadicTests(unittest.TestCase):
    def test_longest(self):
        for n, _, _, rows in witnesses():
            self.assertEqual(len(rows), [20, 17, 15, 12, 1][n])
            self.assertEqual(sum(r['g'] > 1 for r in rows), [7, 5, 6, 2, 1][n])
            self.assertEqual(max(r['v2'] for r in rows), [5, 3, 2, 1, 3][n])

    def test_families(self):
        for kind, _, d, rows in families():
            if kind == 'grid':
                for r in rows:
                    self.assertEqual((r['g'], r['f'], r['x']-r['u']), (1, 1, d))
            else:
                self.assertEqual(rows[0]['g'], d*d)
                self.assertEqual(rows[0]['f'], d)
                self.assertTrue(rows[0]['power_loss'])
                self.assertEqual(rows[1]['M'], d)

    def test_signed_and_even(self):
        self.assertIsNone(order2(0))
        self.assertEqual(order2(-24), 3)
        rows = [next(trace(u, v, 2, 1)) for v in range(2, 60)
                for u in range(1, v) if gcd(u, v) == 1]
        self.assertTrue(any(r['c'] < 0 for r in rows))
        self.assertTrue(any(r['c'] > 0 for r in rows))
        # Deleting g from transport fails even modulo the starting scale.
        self.assertTrue(any(r['g'] % 2 == 0 and
                            (r['b']*r['v']//r['g']-r['c']*r['E']) % r['A']
                            for r in rows))

    def test_guards(self):
        for J in range(2, 33):
            distinct = sum(all(p % q for q in range(2, p)) and J % p == 0
                           for p in range(2, J+1))
            self.assertEqual(guards(J, J-1) is not None, distinct > 1)
        self.assertEqual(guards(6, 5), 10)
        self.assertEqual(guards(22, 20), 78)
        for J in range(2, 11):
            for width in range(1, J+1):
                period = lcm(*range(width, J+1))
                brute = next((t for t in range(period)
                              if all(gcd(x, y) > 1 for x in range(t+width-J, t+1)
                                     for y in range(t+width, x+J+1))), None)
                self.assertEqual(guards(J, width), brute)

    def test_height_charges(self):
        # Exhaustive finite version with a fixed strict endpoint and a
        # witness at or after each start (the endpoint may be the witness).
        for values in product(range(1, 6), repeat=5):
            n, C = 5, 2
            w = values+(6, 9)
            last = [all(x > w[i] for x in w[i+1:]) for i in range(n+1)]
            good = [i for i in range(n+1) if last[i] and w[i+1]-w[i] > 1]
            for a in range(n):
                possible = [i for i in good if a <= i and w[i] <= w[a]+C]
                if not possible:
                    continue
                i = possible[0]
                jump = w[i+1]-w[i]
                self.assertLessEqual(Fraction(w[i+1]+C, w[a]+C),
                                     1+(C+1)*Fraction(jump, w[i]))

    def test_sparse_spikes(self):
        # Normalized model Y_{i+1}=B_i Y_i of pairwise coprime inputs.
        Y, w = Fraction(1), {}
        for i in range(1, 2049):
            spike = i in (16, 64, 256, 1024)
            B = Fraction(i+1, i) * (1+Fraction(1, isqrt(i)) if spike else 1)
            w[i] = Y/B
            Y *= B
        for i in (16, 64, 256, 1024):
            self.assertLess(w[i], min(w[j] for j in range(i+1, 2049)))
            self.assertGreater(w[i+1]-w[i], isqrt(i))

    def test_integer_spikes(self):
        # Greedy short search for an exact finite realization. The existence
        # argument for an infinite sequence is separate from this example.
        L = 1
        for i in range(5, 18):
            A = 1 << (1 << i)
            target = Fraction(i+1, i) * (1+Fraction(1, 4) if i == 16 else 1)
            lo = -(-A*target.numerator//target.denominator)
            b = next(x for x in range(lo, lo+10000) if gcd(L, x) == 1)
            self.assertLessEqual(Fraction(b, A)-target, Fraction(1, i**3))
            self.assertEqual(L*b, lcm(L, b))
            L *= b

    def test_level_constants(self):
        # Last visits need not be consecutive. Check the ratio on the
        # whole remaining gap including a late drop and a repeated factor.
        for s in range(20, 160):
            heights = list(range(s, (3*s)//2+2))
            n = len(heights)-1
            heights.extend(range(heights[-1]+1, 2*s+1))
            drop = len(heights)-1
            heights.extend(range(s+1, 2*s+2))
            end = len(heights)-2
            F, G = 1, Fraction(1)
            for i in range(n, end):
                f = 2 if i == drop else 1
                self.assertLess(10*f*heights[i+1], 11*heights[i])
                F *= f
                G *= Fraction(f*heights[i+1], heights[i])
            self.assertEqual(G*heights[n], F*heights[end])
            self.assertLess(11*F, 10*G)

    def test_prefix_transfer(self):
        for v in range(2, 70):
            for u in range(1, v):
                if gcd(u, v) != 1:
                    continue
                rows = list(trace(u, v, 1, 4))
                final = rows[-1]
                end = final['v']*final['b']//final['g']
                for p in (2, 3, 5, 7, 11):
                    if any(r['b'] % p == 0 for r in rows) and max(r['g'] for r in rows) < p*p:
                        self.assertEqual(end % p, 0)


if __name__ == '__main__':
    unittest.main()
