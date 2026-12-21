"""Exact controls for prefix normalization, overlap and moving roots."""
import unittest
from fractions import Fraction
from itertools import product
from math import gcd, prod

from lifts import signed, stages
from normal import audit, census, exact_path, pull_interval, pull_roots, scales, sieve, small_passes, trap
from test_reduced import block


class NormalTests(unittest.TestCase):
    def test_scales(self):
        for D, q in product(range(1, 21), repeat=2):
            for P in range(D):
                if gcd(P, D) != 1:
                    continue
                for a in range(1, q+1):
                    if gcd(a, q) != 1 or a*D <= q*P:
                        continue
                    tail = Fraction(a, q)-Fraction(P, D)
                    h = gcd(a*D-q*P, q*D)
                    self.assertIn(h, scales(q, D))
                    self.assertEqual(h*tail.denominator, q*D)
                    self.assertEqual(h*tail.numerator, a*D-q*P)

    def test_trap(self):
        for D, q, b in product(range(1, 13), repeat=3):
            for P in range(D):
                total = q*(Fraction(P, D)+Fraction(1, b))
                a = int(total)+1
                eligible = b <= q*D and 0 < a-total <= Fraction(1, D)
                self.assertEqual(trap(P, D, b, q), a if eligible else None)
        with self.assertRaises(ValueError):
            trap(0, 0, 1, 1)

    def test_interval(self):
        for lo, u, x, g in product(range(1, 18), range(1, 8), range(1, 6), range(1, 5)):
            hi = lo+4
            left, right = pull_interval(lo, hi, u, x, g)
            self.assertEqual(list(range(left, right+1)), [
                y for y in range(1, 40) if lo*g*u <= y*(y+g*x) <= hi*g*u])

    def test_binary(self):
        for p in (2, 3, 5, 7, 11):
            for u, x, g in product(range(p), repeat=3):
                roots = pull_roots(p, (u, x, g), {0, 1})
                self.assertLessEqual(len(roots), 4)
                self.assertEqual(roots, {v for v in range(p)
                                          if v*(v+g*x) % p in (0, g*u % p)})

    def test_signed(self):
        for P in (2, 3, 5, 7, 11, 30):
            data = list(signed(P, 17, 1))*2
            roots = sieve([step[:3] for step, *_ in data])
            for i, (_, v, _, _) in enumerate(data):
                self.assertTrue(all(v % p in S for p, S in roots[i].items()))

    def test_coprime(self):
        path = [r[:3] for r in stages(1600, 1610, (2, 3, 5))]
        self.assertTrue(all(gcd(u, g*x) == 1 for u, x, g in path))
        self.assertTrue(any(not S for obs in sieve(path) for S in obs.values()))

    def test_census(self):
        self.assertEqual(census(), dict(windows=31922, steps=60711, trap_pass=45763,
                         correct=9109, small_correct=2314, nontrivial=9556, common=13844, anchors=107902,
                         singleton_products=29405, multiple_primes=34096, choices=72474,
                         reduced=70569, real=62498, local=62326, joint=61069,
                         exact=61065, full=60719, compatible=60717, ambiguous=8,
                         long_ambiguous=0))

    def test_fixed_alternatives(self):
        self.assertEqual(audit(5, 9, 0, 2)['compatible'], 3)
        self.assertEqual(audit(91, 153, 0, 4)['compatible'], 4)

    def test_two_grids(self):
        # The total denominator is allowed to change between experiments.
        for n, length, u in [(6, 3, 9), (7, 5, 17), (8, 8, 33)]:
            _, v, _, _ = next(block(n, length, u, 1))
            R = prod(range(u, u+length+1))
            w = v+R
            self.assertEqual(gcd(v, w), 1)
            q, P = v*w, u*(v+w)
            self.assertEqual(gcd(P, q), 1)
            steps = [(x, x+1, 1) for x in range(u, u+length)]
            bands = []
            for j in range(length+1):
                scale = (u+j)*(1 << (1 << (n+j)))
                bands.append((7*scale//8, 9*scale//8))
            for y in (v, w):
                a = P+u*(q//y)
                self.assertEqual(gcd(a, q), 1)
                self.assertEqual(Fraction(a, q)-Fraction(P, q), Fraction(u, y))
                self.assertTrue(exact_path(y, steps, bands))
                self.assertNotEqual(trap(P, q, 1+(y+1)//u, q), a)

    def test_convergents(self):
        for D in range(1, 41):
            for P in range(D):
                if gcd(P, D) != 1:
                    continue
                for b in range(1, 35):
                    brute = []
                    for q in range(1, (D+1)//2):
                        a = trap(P, D, b, q)
                        if a is not None and gcd(a, q) == 1:
                            brute.append((a, q))
                    self.assertEqual(list(small_passes(P, D, b)), brute)

    def test_multiples(self):
        # q=3, a=1, Z=4. The outgoing residual is between one and four.
        for P in (101, 503, 1001):
            D = 3*P+4
            b = 3*D//4+1
            self.assertEqual(trap(P, D, b, 3), 1)
            for r in range(1, (b-1)//6+1):
                self.assertEqual(trap(P, D, b, r), r//3 if r % 3 == 0 else None)
