import unittest
from collections import Counter
from math import gcd

from curvature import audit, census, controls, defect, local, reversals, staircase
from singleton import replay


class Curvature(unittest.TestCase):
    def test_rounding_boundaries(self):
        # d^2=x with a constant positive step, and equality in the cubic test.
        self.assertEqual(audit([100, 110, 120, 130]), [1])
        self.assertEqual(audit([4, 6, 8, 10]), [1])
        self.assertEqual(audit([1, 2, 4, 8, 16]), [0, 0])
        self.assertEqual(audit([16, 16, 16, 16]), [0])
        for a in range(-4, 5):
            for b in range(-4, 5):
                for c in range(-4, 5):
                    audit([64, 64+a, 64+a+b, 64+a+b+c])

    def test_actual_windows(self):
        self.assertEqual(census(), {(False, True): 174})
        b = 4162207343
        word, err, why = replay(5, b, 26, 25, 4)
        self.assertEqual((word, err, why), ((26, 25, 26, 25, 26), -4, 'height'))
        self.assertEqual([defect(*word[i:i+4]) for i in (0, 1)], [-140505, 124899])
        self.assertEqual(list(reversals(word, audit(word))), [(True, True)])
        for x, y, z in zip(word, word[1:], word[2:]):
            self.assertEqual(gcd(b, y), 1)
            b = (x*b*b+z)//y-b

    def test_height_controls(self):
        stats = Counter()
        for _, w in controls():
            stats.update(reversals(w, audit(w)))
        self.assertEqual(stats, {(False, True): 768, (True, True): 423})

    def test_polynomial_and_irregular(self):
        for power in (1, 2, 3):
            word = [i**power for i in range(40, 100)]
            self.assertEqual(set(audit(word)), {1})
        oscillating = [i*i+(-1)**i for i in range(40, 100)]
        self.assertEqual(audit(oscillating), [(-1)**(i+1) for i in range(57)])
        word = list(staircase(65536))
        for block in zip(word, word[1:], word[2:], word[3:]):
            self.assertGreater(local(*block), 0)
