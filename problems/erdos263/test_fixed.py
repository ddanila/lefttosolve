"""Cross-check the optimized fixed-orbit census and arithmetic lemmas."""
from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import subprocess
import tempfile
import unittest

from fixed import combine, replay, totients
from test_reduced import block, step


class FixedTests(unittest.TestCase):
    def test_reference(self):
        # Exhaustive independent classification, including all event counts.
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp)/'fixed'
            subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                            'fixed.cpp', '-lgmpxx', '-lgmp', '-o', binary], check=True)
            files = [Path(tmp)/str(i) for i in range(1, 4)]
            for i, file in enumerate(files, 1):
                file.write_bytes(subprocess.check_output([binary, str(i), '128', '3']))
            total, stats, peaks = combine(128, files)
            self.assertEqual(total, 5022)
            for n in range(5):
                row = [0]*9
                peak = 0
                for d in range(1, 129):
                    for a in range(1, d+1):
                        if gcd(a, d) != 1:
                            continue
                        label, counts = replay(a, d, n)
                        row[['low', 'high', 'unit'].index(label)] += 1
                        peak = max(peak, counts[0])
                        for j, value in enumerate(counts, 4):
                            row[j] += value
                self.assertEqual(row, stats[n])
                self.assertEqual(peak, peaks[n][0])

    def test_saved_census(self):
        for limit, files in [(10000, ['fixed-results/10000.txt']),
                             (100000, [f'fixed-results/{i}.txt' for i in range(1, 9)])]:
            total, stats, peaks = combine(limit, files)
            self.assertTrue(all(sum(row[:3]) == total for row in stats))
            self.assertEqual([x[0] for x in peaks],
                             [16, 13, 11, 9, 0] if limit == 10000 else [20, 17, 15, 12, 1])

    def test_short_block(self):
        # A K-step edge from <= t to >= t+K has endpoints divisible
        # by a common prime. Every shorter crossing lands on a banned level.
        for primes in [(2, 5), (3, 5, 7), (2, 3, 5, 7), (5, 2, 3, 7, 11)]:
            k = len(primes)
            for start in range(1, 20):
                t = next(x for x in range(start, start+prod(primes))
                         if all((x+i) % p == 0 for i, p in enumerate(primes)))
                for a in range(max(1, t-k+1), t+1):
                    for z in range(t+1, a+k+1):
                        if gcd(a, z) == 1:
                            self.assertLess(z-t, k)
                            self.assertEqual(z % primes[z-t], 0)
        # Without the prescribed endpoint residue the full jump can work.
        self.assertEqual(gcd(4, 7), 1)
        self.assertEqual(5 % 5, 0)
        self.assertEqual(6 % 2, 0)

    def test_totient_count(self):
        self.assertEqual(sum(totients(10000)), 30397486)
        self.assertEqual(sum(totients(100000)), 3039650754)

    def test_witness(self):
        for j, (u, v, k) in enumerate([(45333, 76529, 20), (24825, 98909, 17),
                                        (5919, 91961, 15), (257, 81391, 12),
                                        (3, 98312, 1)]):
            self.assertEqual(replay(u, v, j)[1][0], k)

    def test_absorbing(self):
        for a in (2, 4, 16, 256):
            for r in (Fraction(1, 2), 1, Fraction(3, 2)):
                x = Fraction(3*a, 2)
                self.assertGreater(2*x*(x+r)/r, 3*a*a)
                if a > 2:
                    x = Fraction(a, 2)-1
                    self.assertLess(2*(x*(x+r)/r+1), a*a)

    def test_prime_power_exit(self):
        seen = set()
        for v in range(2, 96):
            for u in range(1, v):
                if gcd(u, v) != 1:
                    continue
                for b in range(v//u+1, v//u+9):
                    _, z, g = step(u, v, b)
                    for p in (2, 3, 5, 7):
                        power = p
                        while v % power == 0:
                            if z % power:
                                seen.add(power)
                                self.assertEqual(b % power, 0)
                                self.assertEqual(g % (power*p), 0)
                                self.assertEqual((g*gcd(b, v)) % (power**2*p), 0)
                            power *= p
        self.assertTrue({2, 3, 4, 8} <= seen)

    def test_support(self):
        # Check the deficit at every endpoint of finite rational trajectories.
        for u, v in [(1, 6), (19, 31), (17, 47), (9, 16)]:
            L, cost = 1, 1
            for n in range(1, 5):
                b = v//u+2
                u, v, g = step(u, v, b)
                cost *= g*gcd(L, b)
                L = lcm(L, b)
                d, p, count = v, 2, 0
                while p*p <= d:
                    if d % p == 0:
                        count += 1
                        while d % p == 0:
                            d //= p
                    p += 1
                count += d > 1
                self.assertLessEqual(2**max(n-count, 0), cost)

    def test_weights(self):
        # Exact terminal form, valid without assuming an infinite future minimum.
        for d in (1, 2, 5):
            rows = list(block(8, 6, 8*d+1, d))
            b0, A = rows[0][2:]
            factors = []
            weight = Fraction(1)
            for j, (u, v, b, scale) in enumerate(rows[:-1]):
                x, _, c, newscale = rows[j+1]
                factors.append(Fraction(u, rows[0][0]))
                weight = weight**2*factors[-1]
                self.assertEqual(weight, prod(f**(2**(j-i)) for i, f in enumerate(factors)))
                Y = Fraction(c*x, newscale*rows[0][0])
                self.assertLess(weight*Y, Fraction(b0, A)**(2**(j+1)))

    def test_spacing(self):
        for p in (2, 3, 5, 7, 11):
            for q in range(p+1, 200):
                for u in range(2, 100):
                    if p*p*u < 2*(u+p*q):
                        self.assertLess(p*u, 4*q)
        # Large support and separation can coexist in abstract data.
        primes = (2, 101, 10007, 1000003)
        self.assertTrue(all(100*p < 4*q for p, q in zip(primes, primes[1:])))

    def test_false_local_minimum(self):
        # A finite prefix can rise at a dyadic input with zero displacement.
        u, v, b = 10, 16*10-11, 16
        x, _, g = step(u, v, b)
        self.assertEqual((x, g), (11, 1))
        self.assertGreater(g*x, u)
        self.assertLessEqual(b**4*u, 16**4*(u+1))


if __name__ == '__main__':
    unittest.main()
