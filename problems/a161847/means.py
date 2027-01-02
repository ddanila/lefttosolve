"""Finite samples of the square-rank ratio, with exact comparisons.

Optional arguments are the numerator and denominator b-files from OEIS.
The segmented sieve uses one byte per odd integer in a block. Ranks are
one-based, including the prime 2. NumPy only accelerates the sieve.
"""
import argparse
from fractions import Fraction
from math import gcd, isqrt, log
from pathlib import Path

import numpy as np


def primes_at(ranks):
    """Stop when all requested ranks have been reached."""
    want = sorted(set(ranks))
    if not want or want[0] != 1:
        raise ValueError("the first requested rank must be 1")
    if len(want) == 1:
        return {1: 2}
    out = {1: 2}
    i, seen = 1, 1
    width = 1 << 20
    base_limit = 1 << 17
    base = bytearray(b"\1") * base_limit
    for p in range(2, isqrt(base_limit) + 1):
        if base[p]:
            base[p*p::p] = bytes((base_limit-1-p*p)//p + 1)
    odd = [p for p in range(3, base_limit, 2) if base[p]]
    for lo in range(3, base_limit**2, 2 * width):
        hi = min(lo + 2 * width, base_limit**2)
        block = np.ones((hi-lo+1)//2, dtype=bool)
        for p in odd:
            if p*p >= hi:
                break
            j = max(p*p, ((lo+p-1)//p)*p)
            if j % 2 == 0:
                j += p
            block[(j-lo)//2::p] = False
        end = seen + int(np.count_nonzero(block))
        if want[i] <= end:
            positions = np.flatnonzero(block)
            while i < len(want) and want[i] <= end:
                k = want[i]
                out[k] = lo + 2 * int(positions[k-seen-1])
                i += 1
            if i == len(want):
                return out
        seen = end
    raise ValueError("increase base_limit")


def check_file(path, values):
    count = 0
    for line in path.read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            n, v = map(int, line.split())
            count += 1
            if n != count or values[n] != v:
                raise ValueError((path, n, v, values.get(n)))
    if not count:
        raise ValueError("empty b-file")
    print(f"{path.name} matched {count} terms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files", type=Path, nargs=2)
    args = parser.parse_args()
    size = 1 << 14
    ranks = list(range(1, size+1))
    primes = primes_at(ranks + [k*k for k in ranks])
    if (primes[1], primes[100], primes[1000**2]) != (2, 541, 15485863):
        raise ValueError("prime rank check failed")
    print(f"p({size**2}) = {primes[size**2]}")
    num, den = {}, {}
    scale = 10**12
    sums, dips = [0], [0]
    for k in range(1, size):
        x, y = primes[(k+1)**2] - primes[k*k], primes[k]
        factor = gcd(x, y)
        num[k], den[k] = x//factor, y//factor
        # The exact mean is in [printed floor, printed floor + 2/scale).
        sums.append(sums[-1] + x*scale//y)
        dips.append(dips[-1] + (x < 4*y))
    low, index = min((Fraction(num[k], den[k]), k) for k in range(2, size))
    if low <= 4 or dips[-1] != 1:
        raise ValueError("unexpected small ratio")
    print(f"minimum for 2 <= k < {size} at {index} is {low}")
    if args.files:
        for path, data in zip(args.files, (num, den)):
            check_file(path, data)

    def report(start, length):
        end = start + length - 1
        floor = (sums[end] - sums[start-1]) // length
        count = dips[end] - dips[start-1]
        whole, frac = divmod(floor, scale)
        return f"{whole}.{frac:012d}  {count:5}"

    print("   n     mean 1..n       dips     mean n..2n-1   dips    deviation")
    for j in range(4, 14):
        n = 1 << j
        approx = (sums[2*n-1] - sums[n-1]) / (n*scale)
        dev = log(n)*(approx-4) + 2*log(log(n))
        print(f"{n:5}   {report(1,n)}    {report(n,n)}   {dev:.6f}")


if __name__ == "__main__":
    main()
