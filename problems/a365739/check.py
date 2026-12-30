#!/usr/bin/env python3
"""Check both A365739 scans against small exact data and published benchmarks."""

from argparse import ArgumentParser
from bisect import bisect_right
from math import gcd
from pathlib import Path
import subprocess

TABLE_ONE = {
    10000: (1276, 1261),
    11776: (1459, 1457),
    20000: (2312, 2297),
    30000: (3298, 3294),
    31956: (3491, 3489),
    40000: (4267, 4244),
    44350: (4676, 4657),
    50000: (5197, 5168),
    100000: (9656, 9595),
    1000000: (78562, 77681),
}


def longest(data, limit):
    """Quadratic DP indexed by the last label, with its own threshold."""
    lengths = []
    for i, t in enumerate(data):
        if t <= limit:
            lengths.append(1 + max((k for j, k in enumerate(lengths)
                                    if data[j] <= t), default=0))
        else:
            lengths.append(0)
    return max(lengths, default=0)


def reference(n):
    all_values, sub = [], []
    last = excess = count = 0
    for x in range(1, n + 1):
        totient = sum(gcd(k, x) == 1 for k in range(1, x + 1))
        prime = x > 1 and all(x % d for d in range(2, x))
        count += prime
        all_values.append(totient)
        if not prime:
            sub.append(totient)
        a = longest(all_values, x)
        b = longest(sub, x)
        if a - b <= 2:
            last = x
        if a - count != 64:
            excess = x
        threshold = max(t for t in range(x + 1)
                        if longest(all_values, t) <= longest(sub, t) + 2)
        yield x, count, a, b, a - b, a - count, last, excess, threshold


def run(binary, x, mode):
    output = subprocess.check_output([binary, str(x), str(mode)], text=True)
    return [tuple(map(int, row.split())) for row in output.splitlines()]


def read_table(path):
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def check(binary, full):
    expected = read_table(Path(__file__).with_name("expected.txt"))
    assert [row[4] for row in expected if row[0] in {10**k for k in range(10)}] == [
        0, 2, 3, 4, 15, 61, 881, 10394, 111047, 1082674]
    small = list(reference(72))
    for mode in [1, 2]:
        for row in small:
            assert run(binary, row[0], mode)[-1] == row, (mode, row)
        for x, pair in TABLE_ONE.items():
            assert run(binary, x, mode)[-1][2:4] == pair
        for x in [65535, 65536, 65537, 262143, 262144, 262145]:
            assert run(binary, x, mode)[-1] == run(binary, x, 3 - mode)[-1]
        cutoff = 10**9 if full else 10**6
        assert run(binary, cutoff, mode) == [r for r in expected if r[0] <= cutoff]
    print("Both scans match 72 direct calculations, 10 published rows,",
          "six segment boundaries and checkpoints through", cutoff)


def filtered(n):
    """Keep only chains that can pass the prefix test with loss at most two."""
    from array import array
    phi = array("I", range(n + 1))
    for p in range(2, n + 1):
        if phi[p] == p:
            for j in range(p, n + 1, p):
                phi[j] -= phi[j] // p
    a, b, r = [], [], []

    def insert(q, t, i):
        if i == len(q):
            q.append(t)
        else:
            q[i] = t

    for m in range(1, n + 1):
        t = phi[m]
        i = bisect_right(a, t)
        if m == 1 or t != m - 1:
            j = bisect_right(r, t)
            if i <= j + 2:
                insert(r, t, j)
            insert(b, t, bisect_right(b, t))
        insert(a, t, i)
        if m in (100000, 1000000, 10000000):
            print("filtered", m, len(a), len(b), len(r))
            assert len(r) == {100000: 9595, 1000000: 77680, 10000000: 654249}[m]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the replay")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--filter", action="store_true")
    args = parser.parse_args()
    check(args.binary.resolve(strict=True), args.full)
    if args.filter:
        filtered(10**7)
