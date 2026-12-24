import unittest
from itertools import product
from math import gcd

from curvature import audit, controls, staircase
from plateau import (alternating, exact_window, blind_spot, graph, invariant, joins,
                     lift, propagate, reversal_cost, signs, verify)
from singleton import replay


class Plateaus(unittest.TestCase):
    def test_graph(self):
        for p in (2, 3, 4, 5, 6):
            for e in range(p):
                edges = graph(p, e)
                for x, d, b in product(range(p), repeat=3):
                    y, z = x+d, x+2*d+e
                    want = {(y % p, (d+e) % p, c) for c in range(p)
                            if ((b+c)*y-b*b*x-z) % p == 0}
                    self.assertEqual(edges.get((x, d, b), set()), want)
        for p in (2, 3, 4, 5, 7, 8, 9, 11, 13):
            _, table = joins(p)
            for a, b in product(range(p), repeat=2):
                self.assertEqual(bool(table[a][b]), bool(p % 2 or (a % 2 == b % 2 == 0)))

    def test_bridge(self):
        for a in (1, 2):
            for k in (2, 3, 8, 32, 256):
                prefix = [a]*4+[0]*k
                self.assertFalse(propagate(3, prefix+[3-a]*2))
                self.assertTrue(propagate(3, prefix+[a]*2))
        moduli = (2, 3, 4, 5, 7, 8, 9, 11, 13)
        w = blind_spot(moduli, 128)
        verify(w)
        for p in moduli:
            self.assertTrue(all(x % p == 1 for x in w))

    def test_prime(self):
        for p in (3, 5, 7, 11):
            for e in range(1, p):
                edges = graph(p, e)
                states = {u for u in edges if invariant(u[0], u[1], e) % p == 0}
                self.assertTrue(states)
                for _ in range(p):
                    states = {v for u in states for v in edges.get(u, ())}
                self.assertFalse(states)
        self.assertTrue(propagate(3, [0]*10))

    def test_signals(self):
        total = paid = best = 0
        for label, word in controls():
            verify(word)
            if label.startswith(('period', 'alternating', 'one defect')):
                w = word[:8]
                b = exact_window(w)
                seq, count = signs(w, b)
                self.assertEqual(seq, audit(w)[:len(seq)])
                total += len(seq)
                paid += count
                best = max(best, reversal_cost(w, b))
        self.assertEqual((total, paid, best), (64, 13, 3))
        verify(list(staircase(65536)))

    def test_alternating(self):
        for length, bits in [(6, 3), (8, 4), (64, 8), (256, 16)]:
            n, (center, shift, offset), word = alternating(length, bits)
            self.assertEqual(gcd(*word[:2]), 1)
            seq = audit(word)
            self.assertTrue(all(a*b == -1 for a, b in zip(seq, seq[1:])))
            if length == 6:
                b = (center << shift)+offset
                self.assertEqual(replay(n, b, *word[:2], length), (tuple(word), None, 'limit'))
                self.assertEqual(reversal_cost(word, lift(word, b)), length-3)
