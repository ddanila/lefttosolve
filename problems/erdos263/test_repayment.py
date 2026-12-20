"""Exact controls for simultaneous losses and forced double rises."""
from itertools import product
from math import gcd, prod
import unittest

from dyadic import families, guards, order2, trace, witnesses
from test_reduced import block
from runs import check, jacobi, pattern, predecessors, unique


def legs(center, protected=True, square=True):
    """Local model with both adjacent rises strictly positive."""
    for left, right in product(range(1, 4), repeat=2):
        if protected and right == 1:
            continue
        if gcd(center, left) != 1 or gcd(center, right) != 1:
            continue
        if square and not any((left*z*z-right) % center == 0 for z in range(center)):
            continue
        yield left, right


def profile(coeffs, ell):
    """Local square obstruction for an integral polynomial on a clean run."""
    def value(n):
        return sum(c*pow(n, i, ell) for i, c in enumerate(coeffs)) % ell
    squares = {i*i % ell for i in range(ell)}
    return [n for n in range(ell) if value(n) == 0 and
            -value(n-1)*value(n+1) % ell not in squares]


class RepaymentTests(unittest.TestCase):
    def test_multiple_loss(self):
        for P, primes in [(6, [2, 3]), (10, [2, 5]), (30, [2, 3, 5])]:
            x = 17
            b = P*(P*100+1)
            u = P*P*x-1
            v = b*u-P*P*x
            row = next(trace(u, v, 3, 1))
            self.assertEqual((row['g'], row['x'], row['cost']), (P*P, x, P**3))
            self.assertEqual(gcd(P, b*v//row['g']), 1)
            self.assertLessEqual(x*sum(p*p for p in primes), 2*(u-x))

    def test_crossing(self):
        for c in range(4, 501, 12):
            self.assertEqual(list(legs(c)), [(3, 3)])
        self.assertIn((1, 1), legs(4, protected=False))
        self.assertIn((1, 3), legs(4, square=False))
        self.assertIn((1, 3), legs(22))  # 3 is a square modulo 22

    def test_clean_grid(self):
        # The forced pattern can occur throughout a finite dyadic window.
        for center in (16, 40, 100):
            u, v, _, _ = next(block(8, 6, center-3, 3))
            rows = list(trace(u, v, 8, 6))
            self.assertEqual([r['x'] for r in rows], [center+3*i for i in range(6)])
            self.assertTrue(all(r['g'] == 1 for r in rows))

    def test_moving(self):
        for J, expected in enumerate([4, 5, 5, 7, 8, 9, 9, 11, 11], 4):
            k = next(w for w in range(1, J+1) if guards(J, w) is not None)
            self.assertEqual(k, expected)
            t = guards(J, k)+prod(range(k, J+1))
            self.assertTrue(all(gcd(t-h, d) > 1 for d in range(k, J+1)
                                for h in range(d-k+1)))

    def test_specialisation(self):
        self.assertEqual(profile([2, -1, 1], 4), [])
        self.assertEqual(profile([2, -1, 1], 7), [4])
        for ell in (3, 5, 7, 11, 13, 17, 19, 23):
            self.assertFalse(profile([1, 3], ell))
            self.assertEqual(bool(profile([0, 0, 1], ell)), ell % 4 == 3)

    def test_certificates(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
            squares = {a*a % p for a in range(p)}
            for d in range(-60, 61):
                self.assertEqual(jacobi(d, p), 0 if d % p == 0 else
                                 1 if d % p in squares else -1)
        for length in range(1, 33):
            self.assertGreater(check(length), 0)
        with self.assertRaises(ValueError):
            pattern(0)

    def test_cycle(self):
        # Independent forward propagation includes the zero state.
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
            final = []
            for start in range(p):
                w = start
                for i in range(1, p):
                    b = (i+1+w)*pow(i, -1, p) % p
                    w = b*w % p
                final.append(w)
            self.assertEqual(predecessors(p), [j for j, v in enumerate(final) if v == p-1])
            if p == 19:
                self.assertEqual(final.count(18), 1)
                self.assertEqual(final[-1], 18)
        self.assertEqual(unique(100), [19])

    def test_lift(self):
        # Exhaust the residue choices for z at the first unit in a cycle.
        mod = 19**2
        for offset, factor in product(range(19), repeat=2):
            z = 19*factor
            for s in range(1, 19):
                u = 3*s+19*offset
                b = (1+z*pow(u, -1, mod)) % mod
                if s >= 2:
                    self.assertEqual(b, 1)
                z = ((z-3)*b+3) % mod
                self.assertEqual(z, 0)
        # Repeated +3 implies u=1 mod 3 in the chosen progression.
        for w in range(3):
            for _ in range(2):
                w = w*(w+1) % 3
            self.assertEqual(w, 0)

    def test_exact_families(self):
        count = failures = rises = falls = 0
        for _, _, _, rows in list(witnesses())+list(families()):
            for r, s in zip(rows, rows[1:]):
                u, x, y = r['u'], r['x'], s['x']
                self.assertEqual((r['g']*s['g']*y + r['b']**2*u) % x, 0)
                if r['g'] == s['g'] == 1:
                    count += 1
                    self.assertEqual((-u*y-(r['b']*u)**2) % x, 0)
                elif (y+r['b']**2*u) % x:
                    failures += 1
                e, f = order2(r['E']), order2(s['E'])
                if e is not None and f is not None:
                    rises += f > e
                    falls += f < e
        self.assertTrue(min(count, failures, rises, falls) > 0)

if __name__ == '__main__':
    unittest.main()
