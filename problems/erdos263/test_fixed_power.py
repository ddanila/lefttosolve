from dataclasses import replace
from fractions import Fraction
import unittest

from fixed_power import follow, limits, profile, rational_center, scan


class PowerTests(unittest.TestCase):
    def test_constants(self):
        for d, g, bits in [(2, 9, 511), (3, 10, 1051), (5, 12, 2392)]:
            delta, gap, bound, _ = limits(d)
            self.assertEqual((gap, bound), (g, bits))
            self.assertGreaterEqual(2**gap, 100*d*d)
            self.assertLess(Fraction(3*d**3, delta)+Fraction(2*d, 2**gap)
                            + Fraction(d, 2**32), Fraction(1, 4*d))
            self.assertLess(Fraction(4*d*d, delta), 1)
            for r in range(1, d+1):
                self.assertEqual(-Fraction(1, 3)+r+r*(-1+Fraction(1, 8*r)),
                                 -Fraction(5, 24))

    def test_exact_profiles(self):
        c, best = scan()
        self.assertEqual((c['starts'], c['windows'], c['paid']), (1788, 2709, 975))
        self.assertEqual((c['clean'], c['maximal']), (1622, 1621))
        self.assertEqual(best[:2], (15, [84, 85, 86, 95]))
        self.assertEqual(c['exact short center'], 2)

    def test_corruption(self):
        p = follow(84, 5540639, 4, 8)
        profile(p, 0, 3)
        with self.assertRaises(AssertionError):
            profile(replace(p, b=(p.b[0]+1,)+p.b[1:]), 0, 3)

    def test_rational(self):
        self.assertTrue(rational_center(1, 65536, 65536, 65536))
        self.assertFalse(rational_center(1, 65535, 65536, 65536))
