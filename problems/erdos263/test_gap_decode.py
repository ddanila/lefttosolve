"""Finite controls for signed gap reconstruction and local compatibility."""
import unittest
from fractions import Fraction
from math import gcd

from gap_decode import Code, accepts, continuation, decode, replay
from test_reduced import block
from test_error_pair import periodic_rows
from normal import trap
from triples import predict


class GapDecodeTests(unittest.TestCase):
    def test_exhaustive(self):
        for i in range(1, 5):
            cap = 1 << i
            fractions = [Code(c, m) for m in range(1, cap) for c in range(-m, m+1)
                         if 0 < 2*abs(c) < m and gcd(c, m) == 1]
            for b in range(2*cap, 2*cap+6):
                for gap in range(-b*b//2, b*b//2+1):
                    following = b*b-b+1-gap
                    brute = [s for s in fractions if b > 2*cap
                             and 2*abs(b*b*s.c-gap*s.m) < s.m]
                    self.assertLessEqual(len(brute), 1)
                    self.assertEqual(decode(i, b, following), next(iter(brute), None))

    def test_signed_cancellation(self):
        b, following, last = 93, 8969, 70378623
        s, t = decode(5, b, following), decode(6, following, last)
        self.assertEqual((s, t), (Code(-1, 21), Code(1, 8)))
        self.assertEqual(gcd(s.m, b*b), 3)
        self.assertEqual(s.predict(b, following), t)
        self.assertTrue(accepts(5, b, following, last))
        self.assertEqual(Fraction(*s.tail(b)), Fraction(1, b)+Fraction(*t.tail(following)))
        self.assertEqual(decode(5, b, 8145), Code(1, 21))
        self.assertIsNone(continuation(8145, Code(-1, 6)))

    def test_bad_link(self):
        b, following = 93, 8969
        last = continuation(following, Code(-1, 8))
        self.assertEqual(decode(6, following, last), Code(-1, 8))
        self.assertFalse(accepts(5, b, following, last))

    def test_zero_and_dyadic(self):
        for i in range(3, 10):
            b = 1 << (1 << i)
            self.assertIsNone(decode(i, b, b*b-b+1))
            self.assertIsNone(decode(i, b, b*b))
        with self.assertRaises(ValueError):
            decode(-1, 10, 11)

    def test_zero_remainder(self):
        # A local hit with exact division would force the next carry to vanish.
        s = Code(1, 5)
        b = 25
        following = continuation(b, s)
        self.assertEqual(decode(3, b, following), s)
        self.assertEqual(s.predict(b, following), Code(0, 1))
        self.assertFalse(accepts(3, b, following, following**2))

    def test_clean_windows(self):
        for n, length, start in [(6, 3, 9), (7, 5, 17), (8, 8, 33)]:
            rows = list(block(n, length+2, start, 1))
            # A genuine prefix, with a different rational total per window.
            partial = sum(Fraction(1, 1 << (1 << j)) for j in range(n))
            total = partial+Fraction(*rows[0][:2])
            self.assertNotEqual(trap(partial.numerator, partial.denominator, rows[0][2],
                                     total.denominator), total.numerator)
            for j in range(length):
                u, v, b, _ = rows[j]
                following, last = rows[j+1][2], rows[j+2][2]
                s = decode(n+j, b, following)
                self.assertEqual(s, Code(1, u+1))
                self.assertEqual(s.tail(b), (u, v))
                self.assertEqual(partial+Fraction(u, v), total)
                partial += Fraction(1, b)
                self.assertEqual(predict(b, following), last)
                self.assertTrue(accepts(n+j, b, following, last))
                self.assertFalse(accepts(n+j, b, following, last+1))

    def test_periodic_pair_survivors(self):
        for word in [(1, -1), (1, 1, -1, -1)]:
            for i, (_, _, b, following, _, _) in enumerate(periodic_rows(word)):
                if i >= 4:
                    self.assertIsNone(decode(i, b, following))

    def test_replay(self):
        stats = replay(10)
        self.assertEqual((stats['windows'], stats['pairs'], stats['triples']), (41, 17, 4))
        self.assertEqual(stats['alt_windows'], 1)
