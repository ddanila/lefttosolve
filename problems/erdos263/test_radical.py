import unittest
from itertools import product

from radical import (admissible, integral_cut, interval, root_floor, survey,
                     word_product)
from traces import steps


class Radical(unittest.TestCase):
    def test_exact_powers(self):
        for k in range(5):
            for word in product((1, 2, 3, 4), repeat=k+1):
                q = 256**(2**k) * word_product(word[:-1]) * word[-1] // 2
                m = root_floor(q, k)
                self.assertEqual(integral_cut(3, word), m**(2**k) == q)
                lo, hi, unit = interval(3, word, 40)
                self.assertLessEqual(lo**(2**k), (2*unit)**(2**k)*q)
                self.assertGreaterEqual(hi**(2**k), (2*unit)**(2**k)*q)

    def test_direct(self):
        # Independent comparisons of powered endpoints, without roots,
        # scaling classes, or progression clipping.
        for n, depth in [(3, 1), (4, 8)]:
            a = 1 << (1 << n)
            unit = 24*a
            hits = [0]*(depth+1)
            for x in range(1, 2**n+1):
                for y in range(1, 2**n+1):
                    if x == y or not 7*x <= 8*y <= 9*x:
                        continue
                    for b in range(7*a//8, 9*a//8+1):
                        seed, size = (b, x, y), a
                        center = (2*b*x-y)*unit
                        w = x
                        for j in range(depth+1):
                            if not seed:
                                break
                            degree = 2**(j+1)
                            base = (2*a*unit)**degree*w*seed[2]
                            if (8*(center+x)**degree <= 9*base and
                                    7*base <= 8*(center+72*x)**degree):
                                hits[j] += 1
                            w = w*w*seed[2]
                            seed = next(steps(*seed, size), None)
                            size *= size
            self.assertEqual(survey(n, depth)[1], hits)

    def test_last(self):
        self.assertEqual(admissible(4, tuple(range(9, 18))), (72140, 72210))
        self.assertEqual(survey(4, 8)[1], [146813, 18243, 2341, 361, 45, 18, 2, 0, 0])
        b, x, y, a = 72139, 9, 10, 65536
        for _ in range(7):
            b, x, y = next(steps(b, x, y, a))
            a *= a
        self.assertEqual((x, y, -b*b*x % y), (16, 17, 15))
        self.assertLess(8*((b*b*x+15)//y-b), 7*a*a)

    def test_controls(self):
        for n in (3, 4, 5):
            k = 3*(1 << n)
            for word in ([8+j%2 for j in range(k+1)],
                         [17+2*j for j in range(k+1)],
                         [(26+j%2)**3 for j in range(k+1)]):
                self.assertFalse(integral_cut(n, word))
                lo, hi, unit = interval(n, word)
                self.assertEqual(lo//unit, hi//unit)
            # Periodic cubed heights have an integral infinite mean.
            exact = (2 << (1 << n))*26**2*27
            self.assertEqual(hi//unit, exact-1)

    def test_two_more_edges(self):
        from decisive import count

        def check(word, first, last, step, weight):
            if len(word) >= 4:
                low, high = admissible(4, word[:-2])
                self.assertLessEqual(low, first)
                self.assertLessEqual(first+(last-first)//step*step, high)

        count(4, 8, observe=check)

    def test_large_start(self):
        self.assertEqual(survey(5, 3)[1], [51979530270, 6251146498, 635214139, 71907131])
