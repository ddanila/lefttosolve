"""Find collisions of sorted positive factorial pairs in a bounded index range."""

import argparse
from collections import defaultdict
from math import isqrt


def smallest_prime_factors(limit):
    factors = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if factors[multiple] == multiple:
                    factors[multiple] = p
    return factors


def collisions(limit):
    factors = smallest_prime_factors(limit)
    matches = set()
    blocks = 0
    for b in range(2, limit + 1):
        product = 1
        exponents = defaultdict(int)
        for d in range(b - 1, 0, -1):
            entry = d + 1
            if factors[entry] == entry:
                break
            product *= entry
            while entry > 1:
                p = factors[entry]
                exponents[p] += 1
                entry //= p
            blocks += 1
            if max(exponents) > d:
                continue
            endpoints = [1]
            for p, exponent in exponents.items():
                powers = [p**i for i in range(exponent + 1)]
                endpoints = [
                    value * power
                    for value in endpoints
                    for power in powers
                    if value * power <= d
                ]
            for c in endpoints:
                a = c
                remaining = product
                while a > 1 and remaining % a == 0:
                    remaining //= a
                    a -= 1
                    if remaining == 1:
                        matches.add(((a, b), (c, d)))
                        break
    return blocks, matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    blocks, matches = collisions(args.limit)
    neighbors = defaultdict(set)
    for left, right in matches:
        neighbors[left].add(right)
        neighbors[right].add(left)
    assert all(len(others) == 1 for others in neighbors.values()), "triple collision"
    assert all(a < b for a, b in neighbors), "diagonal collision"
    print(f"indices through {args.limit}: {blocks} blocks, {len(matches)} collisions")


if __name__ == "__main__":
    main()
