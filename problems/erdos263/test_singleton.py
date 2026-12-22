import unittest
from math import gcd
from singleton import census, determinant, replay
from decisive import count


class Singleton(unittest.TestCase):
    def test_terminal(self):
        hits, rank, recover, _ = census(4, 3, 8)
        self.assertEqual(hits, count(4, 8))
        self.assertEqual(rank[3:], [157, 15, 2, 0, 0, 0])
        self.assertEqual(recover[3:], [0, 10, 2, 0, 0, 0])
        self.assertEqual(census(4, 5, 8)[:3], (hits, rank, recover))

    def test_signed(self):
        self.assertEqual(replay(4, 72139, 9, 10, 8), (tuple(range(9,18)), -2, 'low'))
        self.assertEqual(replay(4, 72139, 9, 10, 7)[2], 'limit')

    def test_divisors(self):
        def check(word, first, last, step, weight):
            if len(word) < 5:
                return
            x, y, z, w, t = word[-5:]
            D = determinant(word[-5:])
            self.assertEqual((x*z-y*y)*(z*t-w*w)-(y*w-z*z)**2, z*D)
            self.assertEqual(D % (gcd(x,y)*gcd(y,z)*gcd(z,w)), 0)
        count(4, 8, observe=check)

    def test_flat(self):
        for word in [tuple(range(9, 14)), (10, 11, 10, 11, 10)]:
            self.assertEqual(determinant(word), 0)
