"""Count strict reversals in adjacent intervals below the analytic cutoff."""

from array import array
from itertools import accumulate
from math import isqrt


def prime_counts(limit):
    """pi[x] counts primes up to and including x."""
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes(1 + (limit - p * p) // p)
    return array("I", accumulate(sieve))


def intervals(pi, d, k):
    left, middle = d * k, (d + 1) * k
    return pi[middle] - pi[left], pi[middle + k] - pi[middle]


def main():
    stop = 4_000_000
    pi = prime_counts(5 * stop)
    results = [
        ("A342070", (32, 1323, 166, 167)),
        ("A342071", (194, 3977, 424, 425)),
        ("A342839", (876, 11895, 1109, 1111)),
    ]
    print("Sequence count last left right")
    for d, (name, expected) in enumerate(results, 1):
        hits = []
        for k in range(1, stop):
            left, right = intervals(pi, d, k)
            if left < right:
                hits.append(k)
        last = hits[-1]
        actual = len(hits), last, *intervals(pi, d, last)
        print(name, *actual, flush=True)
        if actual != expected:
            raise ValueError(f"{name} returned {actual}, expected {expected}")


if __name__ == "__main__":
    main()
