"""Independent finite checks of the consecutive-error obstruction."""
import unittest
from fractions import Fraction
from itertools import product
from math import gcd

from error_pair import allowed, basis, chain, edge, height, recover_total, replay, shortest
from normal import small_passes, trap
from test_reduced import block


def periodic_rows(word):
    """Actual prefix and two consecutive inputs for each signed-error control."""
    P, D, b = 0, 1, 5
    for i in range(10):
        j = i % len(word)
        x, y = word[j], word[(j+1) % len(word)]
        base = 1+x*y*(1-pow(b, -1, D))
        A = 1 << (1 << (i+1))
        target = A*(i+2)//(i+1)
        c = target+(base-target) % D
        shifts = {sum((word*3)[j+1:j+1+h]) for h in range(len(word))}
        for _ in range(1000):
            if (gcd(c, 6) == gcd(c-1, b) == 1
                    and all(gcd(y+s*(c-1), b) == 1 for s in shifts)):
                break
            c += D
        else:
            raise AssertionError('no admissible lift in the control range')
        yield P, D, b, c, x, y
        P, D, b = b*P+D, b*D, c


class ErrorPairTests(unittest.TestCase):
    def test_shortest(self):
        for d in range(1, 13):
            for a, c, k in product(range(d), range(d), range(1, 5)):
                residues = {(a*t % d, c*t % d) for t in range(d)}
                # (d,0) always belongs, so the closed square suffices.
                want = min(max(abs(x), abs(y)) for x in range(-d, d+1)
                           for y in range(-d, d+1) if (x or y) and not y % k
                           and (x % d, y % d) in residues)
                x, y = shortest(d, a, c, k)
                self.assertIn((x % d, y % d), residues)
                self.assertEqual(y % k, 0)
                self.assertEqual(height((x, y)), want)
                for r, s in basis(d, a, c, k):
                    self.assertIn((r % d, s % d), residues)
                    self.assertEqual(s % k, 0)

    def test_allowed(self):
        for d in range(1, 17):
            for b, B in product(range(1, d+2), range(d+2)):
                want = set()
                residues = {j % d for j in range(-B, B+1) if j}
                for t in range(d):
                    if (b-1)*t % d in residues:
                        want.update(r for r in range(d) if b*r*t % d in residues)
                got = allowed(d, b, B)
                self.assertEqual(got, want)
                self.assertLessEqual(len(got), 2*B*B)

    def test_single_pass_is_insufficient(self):
        # The first edge of the constant-total construction with a changed next input.
        (u, v, b, _), (_, _, c, _) = block(6, 2, 9, 1)
        self.assertEqual(trap(v-u, v, b, 1), 1)
        self.assertEqual(gcd(b-1, v), 1)
        choices = allowed(v, b, (v-1)//b)
        self.assertIn((c-1) % v, choices)
        self.assertNotIn(c % v, choices)
        self.assertGreaterEqual(height(shortest(v, b-1, b*c))*b, v)

    def test_overlap(self):
        for x, y, r, s in product((-3, -1, 1, 2), repeat=4):
            for k, radius in product(range(1, 4), range(1, 8)):
                edges = [((x, k*y), k, radius), ((r, s), 1, radius)]
                want = [(m, n) for m in range(1, radius+1) for n in range(-radius, radius+1)
                        if m*y == n*r and m*max(abs(x), abs(k*y)) <= radius
                        and abs(n)*max(abs(r), abs(s)) <= radius]
                self.assertEqual(chain(edges), min(want, default=()))
        self.assertEqual(chain([((1, 2), 1, 5), ((3, 1), 1, 8)]), ())
        self.assertEqual(chain([((1, 2), 1, 6), ((3, 1), 1, 8)]), (3, 2))
        self.assertEqual(chain([((1, 0), 1, 10)]), ())
        with self.assertRaises(ValueError):
            chain([None])

    def test_constant_total(self):
        # Prescribe a local reduced prefix so that the total stays 1.
        for n, length, start in [(6, 3, 9), (7, 5, 17), (8, 8, 33)]:
            rows = list(block(n, length+1, start, 1))
            edges = []
            for (u, v, b, _), (_, w, c, _) in zip(rows, rows[1:]):
                P, D = v-u, v
                self.assertEqual(gcd(P, D), 1)
                self.assertEqual(w, b*v)
                self.assertEqual(trap(P, D, b, 1), 1)
                self.assertEqual((b-1)*u-v, 1)
                self.assertEqual(gcd(b-1, D), 1)
                self.assertEqual(recover_total(P, D, b, c, 1, 1), Fraction(1))
                e = edge(P, D, b, c, start-1)
                self.assertEqual((height(e[0]), e[1]), (1, 1))
                self.assertEqual(e[0][0], e[0][1])
                edges.append(e)
            self.assertTrue(chain(edges))
            P, D = rows[0][1]-start, rows[0][1]
            self.assertIn((1, 1), small_passes(P, D, rows[0][2]))

    def test_fixed_denominator(self):
        for n, length, start in [(6, 3, 9), (7, 5, 17), (8, 8, 33)]:
            rows = list(block(n, length+1, start, 1))
            edges = []
            for (u, v, b, _), (_, _, c, _) in zip(rows, rows[1:]):
                prefix = Fraction(1, 5)-Fraction(u, v)
                P, D = prefix.numerator, prefix.denominator
                self.assertEqual(trap(P, D, b, 5), 1)
                self.assertEqual(recover_total(P, D, b, c, 1, 1), Fraction(1, 5))
                self.assertIn((1, 5), small_passes(P, D, b))
                edges.append(edge(P, D, b, c, (start-1)//5))
            self.assertTrue(chain(edges))

    def test_recurrent_chains(self):
        # Actual prefixes from 0/1. Neither periodic chain can be the
        # errors of a rational total, although every late edge fits.
        for word in [(1, -1), (1, 1, -1, -1)]:
            edges = []
            for i, (P, D, b, c, x, y) in enumerate(periodic_rows(word)):
                self.assertEqual(gcd(c*(c-1), D*b), 1)
                self.assertEqual(gcd(P, D), 1)
                if i >= 2:
                    result = edge(P, D, b, c)
                    (r, s), k, _ = result
                    self.assertEqual((abs(r), k, r*y), (1, 1, s*x))
                    self.assertIn((c-1) % D, allowed(D, b, 1))
                    edges.append(result)
            multipliers = chain(edges)
            self.assertTrue(multipliers)
            errors = [t*e[0][0] for t, e in zip(multipliers, edges)]
            self.assertEqual(sum(errors), 0)
            self.assertEqual(any(x*(x+y) > 0 for (x, y), _, _ in edges), len(word) == 4)

    def test_exact_gap(self):
        self.assertIsNone(recover_total(1, 5, 4, 13, 1, 16))
        self.assertIsNone(recover_total(1, 5, 4, 14, 0, 0))
        self.assertIsNone(edge(1, 100, 2, 4))
        with self.assertRaises(ValueError):
            edge(2, 4, 3, 7)

    def test_replay(self):
        stats = replay(10)
        self.assertEqual(stats['suffixes'], 58)
        self.assertEqual(stats['alt_suffixes'], 1)
        self.assertEqual(stats['pairs'], 17)
