"""Count strict reversals in adjacent intervals below the analytic cutoff."""

from array import array
from fractions import Fraction
from itertools import accumulate
from math import factorial, isqrt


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


def check_lower_bound_counterexample(pi):
    """Test the separate R1 premise at its first permitted input, using rationals."""
    n = 88_784
    q = Fraction(5697, 500)
    # The positive Taylor series gives exp(q) > partial_sum > n.
    partial_sum = sum(q**i / factorial(i) for i in range(30))
    if not (pi[n] == 8596 and partial_sum > 88_787 > n):
        raise ValueError("Check the prime count and the upper bound on log(88784)")
    # Substituting q for log(n) strictly decreases the proposed lower bound.
    excess = n * (1 / q + 1 / q**2 + 2 / q**3) - pi[n]
    if excess != Fraction(18_090_795_692, 184_900_743_873):
        raise ValueError("Unexpected rational difference at 88784")
    print(f"At n = {n}, the proposed lower bound exceeds pi(n) by more than {excess}")


def main():
    stop = 4_000_000
    pi = prime_counts(5 * stop)
    check_lower_bound_counterexample(pi)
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
