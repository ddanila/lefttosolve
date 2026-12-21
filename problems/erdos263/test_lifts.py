"""Independent controls for height recovery, inverse steps and local graphs."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
import unittest

from dyadic import witnesses
from frequency import floors, growing, profile
from lifts import audit, census, edges, inverse, propagate, signed, solve, stages


class LiftTests(unittest.TestCase):
    def test_inverse(self):
        for u, v, b in product(range(1, 25), range(1, 35), range(1, 15)):
            if gcd(u, v) != 1 or b*u <= v:
                continue
            g = gcd(b*u-v, b*v)
            x, w = (b*u-v)//g, b*v//g
            self.assertEqual(inverse(u, x, g, w), (v, b))
        self.assertIsNone(inverse(2, 1, 1, 2))  # nonsquare discriminant
        self.assertIsNone(inverse(3, 1, 1, 4))  # square, failed divisibility
        self.assertIsNone(inverse(1, 2, 1, 2))  # unreduced endpoint

    def test_census(self):
        self.assertEqual(census(), dict(matches=14543, steps=60711, windows=31922,
                         multiple=35, entries=9029, reentries=113, exits=1770, completed=1770))

    def test_witnesses(self):
        for n, u, v, rows in witnesses():
            depth = min(9, len(rows))
            self.assertEqual(audit(u, v, depth)['steps'], depth, n)

    def test_partial(self):
        for seq in product(range(1, 9), repeat=4):
            L, S, total = 1, 0, Fraction(0)
            for b in seq:
                f = gcd(L, b)
                before = S
                S = (b//f)*S + L//f
                if L//f % 2 and b//f % 2:
                    self.assertNotEqual(before % 2, S % 2)
                L = lcm(L, b)
                total += Fraction(1, b)
                self.assertEqual(Fraction(S, L), total)
                self.assertEqual(L//gcd(S, L), total.denominator)
                for q in (1, 2, 3):
                    U = 10*L-q*S
                    self.assertEqual(gcd(S, L)*gcd(10*total.denominator-q*total.numerator,
                                     q*total.denominator), gcd(U, q*L))
                    for p in (2, 3, 5, 7):
                        if L % p == 0 and q % p:
                            self.assertEqual(U % p == 0, S % p == 0)

    def test_singular(self):
        for m in range(2, 17):
            for a, b in product(range(m), repeat=2):
                self.assertEqual(list(solve(a, b, m)), [x for x in range(m) if (a*x-b) % m == 0])

    def test_signed(self):
        for R in (2, 3, 5, 7, 11, 30):
            for k in (1, 2, 3):
                m = R**k
                rows = list(signed(R, 17, 2))
                for (u, x, g, f, M, N), v, b, w in rows:
                    self.assertEqual((b*u, b*v), (v+g*x, g*w))
                    self.assertIn((b % m, w % m), edges(m, R, u % m, x % m, g, f, M, N, v % m))
                if m <= 1000:
                    self.assertEqual(propagate([row for row, *_ in rows]*2, m, R), 0)

    def test_coprime(self):
        for s in (1295, 1600, 30**4-1):
            values = [s]
            stage = s
            for u, x, g, f, M, N in stages(s, s+4):
                U, V = u*M, x*N
                self.assertEqual(U, values[-1])
                self.assertEqual(gcd(u, g*x), 1)
                self.assertEqual(gcd(U, f*V), M)
                self.assertEqual(gcd(U, V), gcd(M, N))
                self.assertEqual(M*g, N*f)
                self.assertEqual(f*f % g, 0)
                self.assertEqual(gcd(U, prod(growing(stage))), M)
                if f > 1:
                    stage += 1
                    self.assertEqual(V, stage)
                values.append(V)
            self.assertEqual(values[-1], s+4)
            self.assertEqual(profile(values, (2,), 1)['large'], 0)
            self.assertTrue(all(x <= y <= x+1 for x, y in zip(floors(values), floors(values)[1:])))

    def test_path(self):
        path = list(stages(1600, 1610, (2, 3, 5)))
        self.assertEqual(len(path), 887)
        for p, expected in [(2, [2, 2, 2]), (3, [159, 159, 157]), (5, [6, 6, 6])]:
            self.assertEqual([propagate(path, p**k, p) for k in (1, 2, 3)], expected)
            if p != 2:
                self.assertTrue(all(propagate([row], p, p) == 0 for row in path))
        self.assertEqual(propagate(path[157:159], 3, 3), 2)
        self.assertEqual(propagate(path, 900, 30), 2)

    def test_other_primes(self):
        for p, first in [(7, 9), (11, 14)]:
            path = list(stages(1001, 1024, (2, p)))
            for k in (1, 2, 3):
                self.assertEqual(propagate(path, p**k, p), first)

    def test_weighted(self):
        for u, x, g, v, b, c in product(range(3), repeat=6):
            if not u*v*b*c or (b*u-v-g*x) % 3:
                continue
            for w in solve(g, b*v, 3):
                self.assertNotEqual((c*x-w) % 3, g*u % 3)
