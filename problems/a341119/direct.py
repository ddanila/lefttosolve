"""Cross-check every divisor of each input without the shared table transform."""

from functools import cache
from math import isqrt
import sys


@cache
def is_prime(n):
    if n < 2:
        return False
    if n < 1000:
        return all(n % k for k in range(2, isqrt(n) + 1))
    if n % 2 == 0:
        return False
    s = 0
    d = n - 1
    while d % 2 == 0:
        d //= 2
        s += 1
    # Sorenson and Webster, Theorem 1.1. The input bound is checked below.
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if pow(a, d, n) == 1:
            continue
        if not any(pow(a, d << i, n) == n - 1 for i in range(s)):
            return False
    return True


def divisors(n):
    ds = [1]
    for p in range(2, 132):
        if n % p:
            continue
        v = 1
        prev = ds.copy()
        while n % p == 0:
            n //= p
            v *= p
            ds.extend(d*v for d in prev)
    if n != 1:
        raise ValueError("outside the 131-smooth domain")
    return ds


def verify(values):
    examined = 0
    for i, n in enumerate(values):
        if not 0 < n < 2**57:
            raise ValueError(f"value at {i} is outside the tested range")
        ds = divisors(n)
        if sum(d == 3 or (d % 2 == 0 and is_prime(d-1)) for d in ds) != i:
            raise ValueError(f"count mismatch at {i}")
        examined += len(ds)
    print(f"Counted {examined:,} divisors over {len(values):,} rows")
    print(is_prime.cache_info())


if __name__ == "__main__":
    verify(list(map(int, sys.stdin)))
