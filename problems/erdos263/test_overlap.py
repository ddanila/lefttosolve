from math import isqrt, prod
import unittest

from overlap import advance, ancestors, odd_relation, periodic
from words import witnesses_failure


class OverlapTests(unittest.TestCase):
    def test_six(self):
        word = (4, 1, 1, 1, 1, 53361)
        self.assertEqual(ancestors(word)[0], {-4, 8})
        self.assertEqual(ancestors((4,)+word)[0], {-4, 12})
        self.assertTrue(witnesses_failure((4, 4, 1), 17))

    def test_descent(self):
        for d in range(1, 51):
            for r in range(1, 101):
                value = 48*d*d+8*r*r
                self.assertNotEqual(isqrt(value)**2, value)

    def test_exception(self):
        word = (16384,)*3+(1089,)
        roots, dead = ancestors(word)
        self.assertFalse(roots)
        relation = odd_relation(dead)
        self.assertEqual(len(relation), 3)
        self.assertEqual(isqrt(prod(relation))**2, prod(relation))
        self.assertIsNone(odd_relation(ancestors((2116, 15625, 15625, 225))[1]))

    def test_moves(self):
        for p in (2, 3, 5, 7):
            for u in range(p):
                for v in range(p):
                    if not (u or v):
                        continue
                    for d in range(p):
                        t = (u+d) % p
                        expected = {(t, b*v % p) for b in range(p)
                                    if (b*u-v-t) % p == 0 and (t or b*v % p)}
                        self.assertEqual(advance(p, (u, v), d), expected)

    def test_periods(self):
        for p in (2, 3, 5, 7, 11):
            self.assertTrue(periodic(p, (1,)))
        self.assertFalse(periodic(2, (1, 4)))
        self.assertFalse(periodic(3, (1, 9)))
        self.assertTrue(periodic(3, (1, 4)))
        self.assertFalse(periodic(11, (16384,)*3+(1089,)))
