from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
import unittest


def value(x):
    return x*x*(x-1)


def direct(n, low, high, first, last):
    rows = candidates = 0
    hits = set()
    for m in range(first, last+1):
        if m % 3 == 0:
            continue
        t = m if m % 3 == 1 else -m
        k = (t + 2) // 3
        used = set()
        for h in range(low, high+1):
            z = -h if t > 0 else h
            b = 4*(n-value(z))-k*k*(k-2)
            if (27*(n - value(z)) + 4) % t == 0:
                rows += int(z % m not in used)
                used.add(z % m)
                candidates += 1
            v, rem = divmod(b,t)
            if rem:
                continue
            if v < 0:
                continue
            d = isqrt(v)
            if d*d == v and (d+k) % 2 == 0:
                hits.add((t, (k+d)//2, (k-d)//2, z))
    return rows, candidates, hits


def run(n, low, high, first, last, stream=False):
    args = n, low, high, first, last
    p = subprocess.run([exe, *map(str, args), *(['stream'] if stream else [])], check=True, capture_output=True,
                       env={**os.environ, "OMP_NUM_THREADS":"4"}, text=True)
    stats = list(map(int,p.stderr.split()[:-1]))
    assert len(stats) == 9 and tuple(stats[:5]) == args
    answers = {tuple(map(int, row.split())) for row in p.stdout.splitlines()}
    for t,x,y,z in answers:
        assert n == sum(map(value, (x,y,z)))
        assert x >= y and t==3*(x+y)-2 and t*z < 0
        assert first <= abs(t) <= last and low <= abs(z) <= high
    assert len(answers) == stats[-1] == len(p.stdout.splitlines())
    return stats[5],stats[6],answers


class Checks(unittest.TestCase):
    def compare(self, *args):
        oracle = direct(*args)
        self.assertEqual(run(*args), oracle)
        self.assertEqual(run(*args, stream=True), oracle)

    def test_many(self):
        for target in range(-22,25,2):
            self.compare(target,1,382,1,172)

    def test_primes_and_powers(self):
        for target in (7130, -87466, -10180, 10640, 4):
            self.compare(target,1,2111,1,1600)

    def test_high_coordinates(self):
        for bound in (1000000001, 200000000001, 499999999000):
            self.compare(7130,bound,bound+997,1,1212)
        self.compare(7130, 1000000001,1000000287,9999500,10000000)

    def test_switch(self):
        for size in (1599, 1600, 1601, 2001):
            self.compare(7130,1,size,1,7)
        for t in (1, -2, 4, -5, 7, -8, 10, -11):
            k = (t + 2)//3
            # A constructed hit inside each traversal, including near its last block.
            for height in (35, 40):
                z = height if t < 0 else -height
                x = 25
                n = value(x)+value(k-x)+value(z)
                self.compare(n,1,height,1,21)
                self.compare(n,1,1750*abs(t),1,abs(t))

    def test_factor_orders(self):
        for edge in (1, 2, 3, 4, 17, 8**2, 17**2, 65537, 131072, 197551):
            start = max(1, edge-44)
            self.compare(7130, 1000000001, 1000000099, start, edge)

    def test_known(self):
        controls = [(-15220,13847212,-13847212,72653),
                    (4,3,-2,-1)]
        for n,x,y,z in controls:
            t=3*(x+y)-2
            row = (t,x,y,z)
            for streaming in (False, True):
                self.assertIn(row, run(n, max(1,abs(z)-5000), abs(z)+5000, 1, 1000, streaming)[2])


if __name__=="__main__":
    exe=Path(sys.argv.pop(1)).resolve()
    unittest.main()
