import unittest
from math import gcd

from decisive import avoidance, band, count
from traces import census, steps


class Decisive(unittest.TestCase):
    def test_coarse(self):
        for n, depth in [(3, 1), (4, 8)]:
            self.assertEqual(count(n, depth), census(n, depth)[0])

    def test_strict(self):
        for scale in range(100, 160):
            for d in (0, 7, 8, 31):
                lo, hi = band(scale, d)
                for b in range(80, 190):
                    self.assertEqual(lo <= b <= hi, 7*scale <= 8*b <= 9*scale and
                                     abs(scale-b)*(d+1) < b)

    def test_delayed(self):
        size = 65536
        counts = [0]*5
        for x in range(1, 17):
            for y in range(1, 17):
                if x == y or not 7*x <= 8*y <= 9*x:
                    continue
                for b in range(7*size//8, 9*size//8+1):
                    seed, a = (b, x, y), size
                    for k in range(5):
                        if not seed or (k >= 2 and 32*abs(a-seed[0]) >= seed[0]):
                            break
                        counts[k] += 1
                        seed = next(steps(*seed, a), None)
                        a *= a
        self.assertEqual(count(4, 4, 31, 2), counts)

    def test_scaled(self):
        self.assertEqual(count(5, 3), [104152957025, 12505123046, 1271157247, 143965345])

    def test_avoidance(self):
        prev = 1
        for i, (a, p, b, c, r) in enumerate(avoidance(17), 14):
            self.assertTrue(i < c <= 3*i and 0 < r <= 7*c)
            self.assertEqual((gcd(prev, c), gcd(c, r), (b*c-r) % p), (1, 1, 0))
            self.assertTrue(0 <= (a-b)*i <= 13*a)
            prev = c
