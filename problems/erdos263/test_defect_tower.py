import unittest
from fractions import Fraction

from cross_cost import follow
from defect_tower import centers, controls, enclosure, tower


class Defects(unittest.TestCase):
    def test_controls(self):
        rows = [r for _, w in controls() for r in tower(w)]
        self.assertEqual(len(rows), 19*6)
        self.assertEqual(sum(map(len, rows)), 7959)
        self.assertTrue(any(min(r) < 0 for r in rows))

    def test_integer_prefix(self):
        p = follow(84, 5540639, 4, 8)
        self.assertEqual(len(p.b), 3)
        word = [p.u[0]]
        scale = 1
        for g, u in zip(p.g, p.u[1:]):
            scale *= g
            word.append(scale*u)
        data = list(centers(word, 2*p.b[0]*word[0]-word[1]))
        self.assertEqual([b for _, _, b in data], list(p.b[:-1]))
        self.assertEqual(list(tower(word))[1][0]*16,
                         4*data[1][0]**2*(2*word[1]*word[3]-word[2]**2)
                         -16*(data[1][1]-data[0][1]**2)**2)

    def test_free_base(self):
        word = list(range(8, 19))
        data = list(centers(word, 503))
        self.assertEqual(data[0][2], 32)
        self.assertEqual(data[1][2], Fraction(2638, 3))
        self.assertLess(5*data[2][2], 4*32**4)
        ms = [m for _, m, _ in data]
        values = [4*(b-a*a) for a, b in zip(ms, ms[1:])]
        for r, row in enumerate(tower(word)):
            self.assertEqual(values, [(2*p)**(2**(r+1))*t
                                      for (p, _, _), t in zip(data, row[:-1])])
            values = [b-a*a for a, b in zip(values, values[1:])]

    def test_prescribed_base(self):
        lo, hi = enclosure(list(range(9, 91)))
        self.assertLess(Fraction(1299461799, 1000), lo)
        self.assertLessEqual(lo, hi)
        self.assertLess(hi, Fraction(1299461800, 1000))
