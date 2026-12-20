"""Exact controls for the orbit search and small incoming gaps."""
from fractions import Fraction
from math import gcd, lcm, prod
import unittest

from search_orbit import centered, escape, extensions, family, lift, prior, scan, third
from test_reduced import step


class OrbitTests(unittest.TestCase):
    def test_two_term_defect(self):
        for u, v in [(1, 2), (25, 79), (17, 47)]:
            # Subtract exact unit fractions from a rational starting value.
            q, prefix = v, 1
            for _ in range(6):
                b, (w, t, _) = centered(u, v)
                c, (r, a, _) = centered(w, t)
                j = Fraction(q*prefix*u, v)
                self.assertEqual(j.denominator, 1)
                residue = q*prefix*(c+b)-b*c*j
                self.assertEqual(residue, -c*q*prefix*b*Fraction(r, a))
                prefix *= b
                u, v = w, t

    def test_polynomial_pattern(self):
        for k in range(3, 35):
            def numerator(n):
                return n*prod(range(n, n+k))
            def quotient(n):
                return Fraction(numerator(n)-numerator(-k), n+k)
            scale = -numerator(-k)
            self.assertNotEqual(scale, 0)
            for i in range(1, 4):
                value = quotient(i-k)
                self.assertEqual(value.denominator, 1)
                self.assertEqual(i*value, scale)
            d = abs(scale)//2
            # Periodic transfer of the three negative or zero arguments.
            start = d+1-k
            self.assertEqual(quotient(start) % d, 0)
            self.assertEqual(quotient(start+1) % d, 0)
            self.assertNotEqual(quotient(start+2) % d, 0)

    def test_prefix_differences(self):
        # Both repeated factors and fresh denominators.
        for b in ([2, 4, 17, 256, 65539], [3, 5, 23, 303, 71111]):
            for n in range(len(b)-2):
                z = [Fraction(prod(b[:i]), b[i]) for i in range(n, n+3)]
                r, s = [Fraction(b[i]**2, b[i+1]) for i in (n, n+1)]
                self.assertEqual(z[2]-2*z[1]+z[0], z[0]*(r*s-2*r+1))

    def test_rounding_and_escape(self):
        for v in range(2, 100):
            for u in range(1, v):
                if gcd(u, v) != 1:
                    continue
                b, (w, z, g) = centered(u, v)
                self.assertTrue(u < 2*(b*u-v) <= 3*u)
                self.assertEqual(g*w, b*u-v)
                self.assertEqual(g*z, b*v)
                for a in (4, 16, 256):
                    if 2*v >= 3*u*a:
                        self.assertGreaterEqual(2*z, 3*w*a*a)
                    if 4*v <= u*a:
                        self.assertLessEqual(4*z, w*a*a)
        self.assertEqual(escape(25, 79, 10, 1), (4, 'unit'))

    def test_scan(self):
        for s in range(5):
            counts, longest = scan(128, 16, s)
            self.assertEqual(sum(counts.values()), 5021)
            self.assertNotIn('undecided', counts)
            self.assertLessEqual(longest[0], 8)

    def test_incoming_gap(self):
        # Branches need not use the same cancellation factor.
        unequal = False
        for w in range(2, 26):
            for v in range(w+1, 150):
                if gcd(w, v) != 1:
                    continue
                previous = []
                for b in range(2, 30):
                    d = gcd(v+b*w, b*v)
                    r, a = (v+b*w)//d, b*v//d
                    x, z, g = step(r, a, b)
                    self.assertEqual((x, z), (w, v))
                    self.assertEqual(g*d, b*b)
                    self.assertEqual(prior(w, v, b), (r, a) if g == 1 else None)
                    if g*w >= 2*r:
                        break
                    for y, h in previous:
                        m = lcm(h, g)
                        self.assertGreaterEqual(y*(m//h)-r*(m//g), 3)
                        unequal |= g != h
                    previous.append((r, g))
        self.assertTrue(unequal)

    def test_lifts_exhaustive(self):
        for b in range(2, 100):
            for side in range(2):
                direct = [j for j in range(b*b)
                          if (family(j, side)[1]+b*family(j, side)[0]) % (b*b) == 0]
                self.assertEqual(sorted(lift(b, side)), direct)

    def test_family(self):
        left, right = extensions(10000)
        self.assertEqual((len(left), len(right)), (201, 791))
        self.assertFalse(left.keys() & right.keys())
        self.assertEqual(list(third(left, 0)), [])
        self.assertEqual(list(third(right, 1)), [(35334, 259, 16)])


if __name__ == '__main__':
    unittest.main()
