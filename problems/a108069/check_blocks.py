"""Find collisions of sorted positive factorial pairs in a bounded index range."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from math import isqrt, prod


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
        minimum_factorial = 1
        largest_prime = 1
        for d in range(b - 1, 0, -1):
            entry = d + 1
            if factors[entry] == entry:
                break
            product *= entry
            minimum_factorial *= b - d + 1
            while entry > 1:
                p = factors[entry]
                largest_prime = max(largest_prime, p)
                entry //= p
            blocks += 1
            # A matching lower block is longer and contains a multiple
            # of every prime factor of the upper product.
            if product % minimum_factorial or largest_prime > d:
                continue
            # Every product of length u is divisible by u!, so the
            # first missing factorial factor ends the length search.
            length = b - d + 1
            quotient = product // minimum_factorial
            while length < d:
                first_endpoint = max(largest_prime, length + 1)
                if first_endpoint > d:
                    break

                def interval_product(endpoint):
                    return prod(range(endpoint - length + 1, endpoint + 1))

                offset = bisect_left(
                    range(first_endpoint, d + 1), product, key=interval_product
                )
                c = first_endpoint + offset
                if c <= d and interval_product(c) == product:
                    matches.add(((c - length, b), (c, d)))
                length += 1
                if quotient % length:
                    break
                quotient //= length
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
