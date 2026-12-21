"""Finite tests. A minimum below is always truncated at the observed endpoint."""
from fractions import Fraction
from math import gcd, lcm, prod
import unittest

from decisive import count
from retained import adversarial, audit, control, history, hybrid, prime_word
from test_reduced import step


class Retention(unittest.TestCase):
    def test_splits(self):
        for n, depth in [(3, 1), (4, 8), (5, 3)]:
            levels = count(n, depth)
            for split in ([0, 1] if n == 3 else [2, 4] if n == 4 else [3]):
                hits, ends, _ = hybrid(n, split, depth)
                self.assertEqual(hits, levels)
                self.assertEqual(sum(ends.values()), levels[split])

    def test_all_five(self):
        hits, ends, best = hybrid(5, 5, 17)
        self.assertEqual(hits, [104152957025, 12505123046, 1271157247, 143965345,
                                17296814, 4429114, 851028, 227247, 61750, 16906, 3549,
                                907, 210, 62, 20, 7, 1, 0])
        self.assertEqual(sum(ends.values()), hits[5])
        self.assertEqual(best[16], (4141127173, tuple(range(29, 11, -1))))
        self.assertEqual(ends[16, 'input'], 1)

    def test_last_seed(self):
        # Independent forward replay via the scaled denominator.
        n, b, x, y = 5, 4141127173, 29, 28
        self.assertFalse(history(n, b, x, y))
        D = b*x-y
        for k in range(18):
            a = 1 << (1 << (n+k))
            b = 1+(2*D+x)//(2*x)
            y = b*x-D
            self.assertEqual(7*a <= 8*b <= 9*a, k <= 16)
            self.assertEqual(y, 28-k)
            if k < 17:
                D *= b
                x = y

    def test_backward(self):
        self.assertIn((227, 9, 2035), history(4, 57744, 8, 7))
        self.assertFalse(history(4, 72139, 9, 10))

    def test_refund(self):
        rows, reason = audit(3, 25, 6547, 4)
        self.assertEqual([r['jump'] for r in rows], [3, -1])
        self.assertEqual([r['retained'] for r in rows], [2, 0])
        self.assertEqual(rows[-1]['cost'], 1)
        self.assertIn(reason, ('input', 'height'))

    def test_loss(self):
        rows, _ = audit(3, 8, 2071, 4)
        self.assertEqual([(r['g'], r['f']) for r in rows], [(1, 1), (10, 10)])
        self.assertEqual(rows[1]['cost'], 100)
        self.assertEqual(rows[0]['retained'], 0)
        with self.assertRaises(ValueError):
            audit(3, 8, 2071, 2, q=1)

    def test_variable(self):
        pool = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
                157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
        checked, (score, word, v) = adversarial(8, pool, 7)
        self.assertEqual(checked, 1200)
        self.assertEqual(word, (113, 127, 139, 149, 157, 163, 179, 193))
        self.assertEqual(score[:3], (7, Fraction(193, 113), 6))
        rows, reason = audit(8, word[0], v, 7)
        self.assertEqual(reason, 'limit')
        self.assertEqual([r['retained'] for r in rows], [14, 12, 10, 8, 6, 16, 14])
        self.assertTrue(all(r['cost'] == 1 for r in rows))
        with self.assertRaises(ValueError):
            prime_word(8, [16, 18])

    def test_constant(self):
        rows, _ = control(8, 6, 241, 29)
        self.assertEqual(len(rows), 6)
        for r in rows:
            self.assertEqual((r['jump'], r['cost']), (29, 1))
        self.assertEqual(prod(r['rate'] for r in rows), Fraction(415, 241))

    def test_exact_power(self):
        # q=1, v divides L. The algebraic entry cost needs no asymptotics.
        entries, exits = set(), set()
        for v in range(2, 45):
            for u in range(1, v):
                if gcd(u, v) > 1:
                    continue
                for L in (v, 2*v, 3*v, 5*v, 7*v):
                    U = L*u//v
                    for b in range(v//u+1, v//u+16):
                        x, y, g = step(u, v, b)
                        V, f = lcm(L, b)*x//y, gcd(L, b)
                        for p in (2, 3, 5, 7):
                            if L % p or (U % p == 0) == (V % p == 0):
                                continue
                            power = p
                            while L % (power*p) == 0:
                                power *= p
                            self.assertEqual(f % power, 0)
                            if V % p == 0:
                                self.assertNotEqual(b % (power*p), 0)
                                self.assertEqual(g % (power*p), 0)
                                self.assertEqual(g*f % (power*power*p), 0)
                                entries.add(p)
                            else:
                                exits.add(p)
        self.assertEqual(entries, {2, 3, 5, 7})
        self.assertEqual(exits, entries)
