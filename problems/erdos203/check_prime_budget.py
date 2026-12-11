"""Bound the total reciprocal order-product for primes up to a cutoff."""

import argparse
from math import isqrt


def smallest_prime_factors(limit: int) -> list[int]:
    factors = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime] == prime:
            for multiple in range(prime * prime, limit + 1, prime):
                if factors[multiple] == multiple:
                    factors[multiple] = prime
    return factors


def order(base: int, prime: int, factors: list[int]) -> int:
    result = remaining = prime - 1
    while remaining > 1:
        divisor = factors[remaining]
        while remaining % divisor == 0:
            remaining //= divisor
        while result % divisor == 0 and pow(base, result // divisor, prime) == 1:
            result //= divisor
    return result


def prime_budget(limit: int) -> tuple[int, int]:
    factors = smallest_prime_factors(limit)
    scale = 10**15
    count, bound = 0, 0
    for prime in range(5, limit + 1):
        if factors[prime] != prime:
            continue
        period_area = order(2, prime, factors) * order(3, prime, factors)
        bound += (scale + period_area - 1) // period_area
        count += 1
    return count, bound


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=1_000_000)
    args = parser.parse_args()
    if args.limit < 5:
        parser.error("limit must be at least five")
    count, bound = prime_budget(args.limit)
    whole, fraction = divmod(bound, 10**15)
    print(f"{count} primes up to {args.limit}")
    print(f"total reciprocal order area at most {whole}.{fraction:015d}")
