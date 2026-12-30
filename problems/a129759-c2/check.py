"""Check the first 10,000 largest prime divisors of Landau's function.

Run with an optional path to the OEIS A129759 b-file. No network use.
"""

import argparse
from hashlib import sha256
from pathlib import Path
from math import lcm, prod
from fractions import Fraction


def primes_up_to(n):
    flags = bytearray([1]) * (n + 1)
    for p in range(2, n + 1):
        if flags[p]:
            yield p
            for j in range(p * p, n + 1, p):
                flags[j] = 0


def landau(n):
    best = [1] * (n + 1)
    maximum = [1] * (n + 1)
    for p in primes_up_to(n):
        for j in range(n, p - 1, -1):
            power = p
            while power <= j:
                candidate = power * best[j - power]
                if candidate > best[j]:
                    best[j], maximum[j] = candidate, p
                power *= p
    return best, maximum


def brute(n, bound):
    """Enumerate all partitions recursively and return the maximum lcm."""
    if n == 0:
        yield 1
    for part in range(1, min(n, bound) + 1):
        for tail in brute(n - part, part):
            yield lcm(part, tail)


def unit_log(a, b):
    """Enclose log(a/b) by summing the atanh series at (a-b)/(a+b)."""
    assert 0 < b <= a <= 2 * b
    x = Fraction(a - b, a + b)
    total = 0
    term = 2 * x
    for k in range(10):
        total += term / (2 * k + 1)
        term *= x * x
    return total, total + term / (21 * (1 - x * x))


LOG2 = unit_log(2, 1)


def log_bounds(n):
    k = n.bit_length() - 1
    lo, hi = unit_log(n, 2**k)
    return lo + k * LOG2[0], hi + k * LOG2[1]


def verify(bfile=None):
    best, largest = landau(10_000)
    for n in range(21):
        assert best[n] == max(brute(n, n))
    witness = [8, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 43]
    assert sum(witness) == 215
    assert best[215] == lcm(*witness) == prod(witness) and largest[215] == 43
    if bfile:
        raw = Path(bfile).read_bytes()
        assert sha256(raw).hexdigest() == (
            "27005784caaf4bb44362b685823d00285675636c2796d9cc2d4e2963e8866ea5"
        )
        pairs = [tuple(map(int, row.split())) for row in raw.splitlines() if row.strip()]
        assert pairs == list(enumerate(largest[1:], 1))
        print("All 10,000 OEIS rows matched.")
    scale = 215 * log_bounds(215)[1]
    # Compare squares after multiplying the positive denominators.
    for n in range(5, 10_001):
        if n != 215:
            assert largest[n] ** 2 * scale < 43**2 * n * log_bounds(n)[0], n
    print(f"g(215) = {best[215]}, largest prime 43.")
    print("Strict comparison for 9,995 other inputs between 5 and 10,000.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bfile", nargs="?")
    verify(parser.parse_args().bfile)
