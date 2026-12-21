"""Controls for trace reconstruction, polynomial separation and clean runs."""
from itertools import product
from math import gcd, prod
import unittest

from test_aggregate import segment
from traces import census, double_crossing, steps


class TraceTests(unittest.TestCase):
    def test_seed_census(self):
        self.assertEqual(census(3, 1)[0], [65, 0])
        self.assertEqual(census(4, 8)[0], [294930, 36519, 4683, 715, 92, 29, 3, 1, 0])
        # Independently enumerate t and solve for c by exact division.
        for b, x, y in product(range(224, 289), range(1, 20), range(1, 20)):
            direct = []
            for t in range(1, 2*y):
                if t != y and 7*y <= 8*t <= 9*y:
                    c, r = divmod(b*b*x+t-b*y, y)
                    if r == 0 and 7*256**2 <= 8*c <= 9*256**2:
                        direct.append((c, y, t))
            self.assertEqual(list(steps(b, x, y, 256)), direct)

    def test_two_crossings(self):
        for p in (5, 7, 11, 13):
            heights, v, inputs = double_crossing(p)
            us, vs, gs = segment(heights[0], v, inputs)
            self.assertEqual(us, heights)
            self.assertEqual(gs, [1]*(p-2))
            self.assertTrue(all(y % p == 0 for y in vs))
            self.assertEqual({x//p for x in us}, {1, 2, 3})
            self.assertEqual((us[-1]+3) % p, 0)
            self.assertGreater(gcd(us[-1]+3, vs[-1]), 1)

    def test_small_traces(self):
        for m in range(2, 120):
            for b in range(m):
                pairs = [(x, b*x % m) for x in range(1, m) if x*x < m
                         and 0 < (b*x % m)**2 < m]
                self.assertTrue(all(x*v == y*u for (x,y),(u,v) in product(pairs, repeat=2)))
        # Without the size condition, two different ratios survive.
        self.assertEqual((3*1-3) % 5, (3*2-1) % 5)
        self.assertNotEqual(1*1, 3*2)

    def test_polynomial_and_signed_offsets(self):
        count = 0
        for u, v, digits in product(range(1, 10), range(2, 35), product((1, 2, 3), repeat=3)):
            if gcd(u, v) != 1:
                continue
            x, y = u, v
            inputs = []
            for digit in digits:
                b = y//x+digit
                inputs.append(b)
                w, z = b*x-y, b*y
                g = gcd(w, z)
                x, y = w//g, z//g
            us, vs, gs = segment(u, v, inputs)
            for i in range(2):
                if us[i+1] == 1:
                    continue
                count += 1
                b, c = inputs[i:i+2]
                h = gcd(vs[i], vs[i+1])
                t = max(us[j]*prod(gs[:j]) for j in range(i, i+3))
                for coeff in ((1,), (1, -1), (0, 0, 1), (1, -1, 1), (-2, 1, 0, -3)):
                    diff = c-sum(a*b**j for j, a in enumerate(coeff))
                    weight = 1+sum(map(abs, coeff))
                    self.assertLessEqual(gcd(h, diff), weight*t**len(coeff))
                    self.assertLessEqual(gcd(prod(inputs[:i]), diff), weight*t**(len(coeff)+1))
                scale = 2**(2**i)
                r = (b-scale+h//2) % h-h//2
                s = (c-scale**2+h//2) % h-h//2
                self.assertEqual((c-(b-r)**2-s) % h, 0)
                self.assertLessEqual(h, ((1+abs(r))**2+1+abs(s))*t**3)
        self.assertGreater(count, 1000)
