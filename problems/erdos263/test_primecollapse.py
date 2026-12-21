"""Finite exact arithmetic checks. No asymptotic orbit assumptions."""
from fractions import Fraction
from math import gcd
import unittest

from shapes import audit_shapes, overlaps
from cycles import independent


def move(u, v, b):
    w = b*u-v
    assert w > 0
    g = gcd(w, b*v)
    return w//g, b*v//g, g, Fraction(w-u, u)


class CollapseTests(unittest.TestCase):
    def test_loss(self):
        seen = set()
        for v in range(1, 160):
            for u in range(1, 24):
                if gcd(u, v) != 1:
                    continue
                for b in range(v//u+1, v//u+45):
                    x, y, g, _ = move(u, v, b)
                    for p in (2, 3, 5, 7):
                        power = p
                        while v % power == 0:
                            if y % power:
                                seen.add(power)
                                self.assertEqual((b % power, g % (power*p)), (0, 0))
                                if 4*g*x < 5*u:
                                    self.assertLess(2*power*p*x, 3*u)
                            power *= p
        self.assertTrue({4, 8, 9, 25} <= seen)

    def test_signed_carry(self):
        signs = set()
        for u in range(2, 28):
            for v in range(1, 400):
                if gcd(u, v) != 1:
                    continue
                for b in (v//u+1, v//u+2):
                    x, y, g, d = move(u, v, b)
                    for a in (y//x+1, y//x+2):
                        _, _, _, e = move(x, y, a)
                        gap = b*b-b+1-a
                        self.assertEqual((1+d)*(gap+e), b*b*d)
                        r, s = (b-1)*u-v, (a-1)*x-y
                        self.assertEqual(b*b*r, gap*(u+r)+g*s)
                        self.assertEqual(gcd(u+r, g*s), g)
                        if 2*u < b*b and abs(e) < 1:
                            self.assertGreater(gap*d, 0)
                            signs.add((d > 0, e > 0))
        self.assertEqual(len(signs), 4)

    def test_shapes(self):
        self.assertEqual(audit_shapes(list(independent(72)), 72)[0], 1)
        self.assertEqual(overlaps([(9,9,81,1), (81,81,81,1), (1,1,9,441)]),
                         {((1,1,1,1), (81,81,81,1))})
        self.assertTrue(overlaps([(9,9,81,1), (18,162,2,7)]))
        self.assertTrue(overlaps([(9,9,9,1)]))
