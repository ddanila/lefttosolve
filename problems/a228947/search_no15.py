"""Exact interval search for odd squares with fixed support size and 15 not dividing the base."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, prod


@cache
def prime_after(p):
    p += 2
    while any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
        p += 2
    return p


@cache
def has_possible_divisor_sources(primes):
    # Every supported prime q must divide another prime's local divisor sum.
    for q in primes:
        odd_part = q - 1
        while odd_part % 2 == 0:
            odd_part //= 2
        if not any(p != q and pow(p, odd_part, q) == 1 for p in primes):
            return False
    return True


@cache
def outside_factors_of_predecessors(primes):
    outside = []
    for p in primes:
        remaining = p - 1
        for q in primes:
            while remaining % q == 0:
                remaining //= q
        outside.append(remaining)
    return tuple(outside)


def allows_divisor_sum_mod_eight(primes, exponents, exponent_fixed):
    residues = {1}
    for p, exponent, fixed in zip(primes, exponents, exponent_fixed):
        # Four consecutive exponents span the full period modulo 8.
        candidates = (exponent,) if fixed else range(exponent, exponent + 4)
        factors = {(1 + a * (1 + p)) % 8 for a in candidates}
        residues = {(x * y) % 8 for x in residues for y in factors}
    return 1 in residues


def search(support_size):
    stack = [
        (
            (3,) * support_size,
            (False,) * support_size,
            (1,) * support_size,
            (False,) * support_size,
        )
    ]
    visited = 0
    while stack:
        primes, prime_fixed, exponents, exponent_fixed = stack.pop()
        primes = list(primes)
        for i in range(1, support_size):
            if primes[i] <= primes[i - 1]:
                if prime_fixed[i]:
                    break
                primes[i] = prime_after(primes[i - 1])
        else:
            if {3, 5} <= {p for p, f in zip(primes, prime_fixed) if f}:
                continue
            visited += 1
            sigma_upper = prod(
                F(p, p - 1) * (1 - F(1, p ** (2 * e + 1)) if f else 1)
                for p, e, f in zip(primes, exponents, exponent_fixed)
            )
            totient_lower = prod(F(p - 1, p) for p in primes)
            # A fixed later odd prime caps all earlier prime slots.
            prime_upper = [None] * support_size
            cap = None
            for i in reversed(range(support_size)):
                if prime_fixed[i]:
                    cap = primes[i]
                prime_upper[i] = cap
                if cap is not None:
                    cap -= 2
            sigma_lower = prod(
                F(p, p - 1) * (1 - F(1, p ** (2 * e + 1)))
                for p, e in zip(prime_upper, exponents)
                if p is not None
            )
            totient_upper = prod(F(p - 1, p) for p in prime_upper if p is not None)
            if sigma_upper < 1 + totient_lower or sigma_lower > 1 + totient_upper:
                continue
            if all(prime_fixed):
                if not has_possible_divisor_sources(tuple(primes)):
                    continue
                outside_factors = outside_factors_of_predecessors(tuple(primes))
                if any(
                    fixed and gcd(2 * exponent + 1, outside) != 1
                    for exponent, fixed, outside in zip(
                        exponents, exponent_fixed, outside_factors
                    )
                ):
                    continue
                if support_size >= 3 and not allows_divisor_sum_mod_eight(
                    primes, exponents, exponent_fixed
                ):
                    continue
                if all(exponent_fixed):
                    return primes, exponents, visited
            # Compare the first-order tail sizes 1/p and 1/p^(2e+1).
            costs = primes + [p ** (2 * e + 1) for p, e in zip(primes, exponents)]
            choices = (
                i for i, fixed in enumerate(prime_fixed + exponent_fixed) if not fixed
            )
            j = min(choices, key=costs.__getitem__)
            primes = tuple(primes)
            if j < support_size:
                new = primes[:j] + (prime_after(primes[j]),) + primes[j + 1 :]
                stack.append((new, prime_fixed, exponents, exponent_fixed))
                stack.append(
                    (
                        primes,
                        prime_fixed[:j] + (True,) + prime_fixed[j + 1 :],
                        exponents,
                        exponent_fixed,
                    )
                )
            else:
                j -= support_size
                stack.append(
                    (
                        primes,
                        prime_fixed,
                        exponents[:j] + (exponents[j] + 1,) + exponents[j + 1 :],
                        exponent_fixed,
                    )
                )
                stack.append(
                    (
                        primes,
                        prime_fixed,
                        exponents,
                        exponent_fixed[:j] + (True,) + exponent_fixed[j + 1 :],
                    )
                )
    return None, visited


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support_size", type=int, nargs="*")
    args = parser.parse_args()
    sizes = args.support_size or range(1, 5)
    if any(size < 1 for size in sizes):
        parser.error("support sizes must be positive")
    for support_size in sizes:
        print(support_size, search(support_size), flush=True)
