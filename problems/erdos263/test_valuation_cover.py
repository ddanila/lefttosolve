from itertools import product
from math import gcd
import unittest
import json
from pathlib import Path

from cubic_sieve import invariant, value, primes
from nonmonic import factors, targets
from valuation_cover import (binary_units, depths, extension, minimum, mul,
                             order, projection, sqrt_field, survivor, ties,
                             two_test, windows)


def valuation(n, p):
    assert n
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


class CoverTests(unittest.TestCase):
    def test_ties(self):
        for p, e in product((2, 3, 5, 7), (2, 3, 4)):
            cap = 2*e+4
            tied = {v[:3] for v in ties(p, e)}
            for b, c, d in product(range(1, cap+2), range(cap+2), range(cap+2)):
                if min(c, d):
                    continue
                r = invariant((p**e, p**b, p**c, p**d))
                k = min(minimum((e, b, c, d, int(p == 2), int(p == 3))))
                self.assertLess(k, cap)
                if tuple(min(cap, i) for i in (b, c, d)) not in tied:
                    self.assertEqual(valuation(r, p), k)

    def test_stress(self):
        for p in primes(31):
            for k in range(2, 129):
                h = p**k
                row = (p*p, p*p+2*p+h, p+1, 2*h)
                self.assertEqual(valuation(invariant(row), p), k+1)
                self.assertEqual(gcd(*row), 1)
                for i in range(4):  # cubic edge, enough by integer interpolation
                    b = 1+2*p
                    self.assertEqual((b*b*value(row, i)+value(row, i+2)
                                      -2*b*value(row, i+1)) % (p*p), 0)

    def test_binary(self):
        two_test()
        self.assertEqual(depths(4), {2})
        self.assertEqual(binary_units(2), {5, 13})
        self.assertEqual(binary_units(4), {9})
        self.assertEqual(binary_units(5), {1, 9})
        for e in range(7, 17):
            if e % 3:
                self.assertEqual(binary_units(e), {1})

    def test_fields(self):
        for p, f in [(5, (2, 0)), (5, (1, 1, 0)), (7, (2, 0, 0))]:
            self.assertFalse(any((i**len(f)+sum(c*i**j for j,c in enumerate(f))) % p == 0
                                 for i in range(p)))
            elements = list(product(range(p), repeat=len(f)))
            squares = {mul(x, x, f, p) for x in elements}
            for x in elements:
                self.assertEqual(sqrt_field(x, f, p) is not None, x in squares)

    def test_auxiliary(self):
        for p in (5, 7, 11, 13, 17):
            got = projection(p)
            self.assertEqual(set(range(1, p))-got.keys(), {4} if p == 5 else set())
            for r, (u, v) in got.items():
                self.assertEqual(invariant((1, 0, u, v)) % p, r)
                roots = [x for x in range(p) if (x**3+u*x+v) % p == 0]
                self.assertTrue(extension(u, v, p, roots))

    def test_periods(self):
        # Direct comparison for one, two and three large exponents.
        for a, fixed, ps in [(169, -27, (13,)), (36, 1, (2, 3)),
                             (900, -1, (2, 3, 5)), (441, 1, (3, 7))]:
            mods, allowed = survivor(a, fixed, ps)
            rows = set(allowed)
            for ks in product(*(range(12, 12+2*m) for m in mods)):
                r = fixed
                for p, k in zip(ps, ks):
                    r *= p**k
                ok = not (a%2 and r%8 != 5 or a%5 and r%5 == 4)
                for p, k in zip(ps, ks):
                    z = -r//(p**k)
                    if p == 2:
                        ok &= k%4 == 2 and z%16 in binary_units(factors(a)[2])
                    else:
                        ok &= k%4 == 0 and any((x**4-64*z)%p == 0 for x in range(p))
                self.assertEqual(ok, tuple(k%m for k,m in zip(ks,mods)) in rows)
        self.assertEqual(order(3, 16), 4)

    def test_registry(self):
        rows = []
        for a in targets():
            if not any(e > 1 for e in factors(a).values()):
                continue
            for r, free in windows(a):
                if free:
                    mods, allowed = survivor(a, r, free)
                    rows.append([a, r, list(free), mods, list(map(list, allowed))])
        path = Path(__file__).with_name('valuation_classes.jsonl')
        self.assertEqual(rows, [json.loads(line) for line in path.read_text().splitlines()])
        self.assertEqual((len(rows), sum(not r[-1] for r in rows)), (586, 376))

    def test_unbounded(self):
        for a in (9,16,25,48,49,63,75,81,99,169,243,289,361):
            rows = [(r, free) for r, free in windows(a) if free]
            self.assertTrue(rows)
            self.assertTrue(all(not survivor(a, r, free)[1] for r, free in rows))
        self.assertEqual(survivor(121, -27, (11,)), ([4], [(0,)]))
        self.assertEqual(survivor(4, 27, (2,)), ([4], [(2,)]))
