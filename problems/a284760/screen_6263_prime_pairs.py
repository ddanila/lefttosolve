#!/usr/bin/env python3
"""Propose divisor witnesses and modular-sum inputs for the 6263·q·r branch."""

import argparse
from math import isqrt

from generate_prime_range import prime_factors

MODULUS = 6262
SURVIVOR = 3289


def scan(floor, limit):
    """Scan q ≤ r with q*r < limit, using the unique partner above floor."""
    divisors = []
    pairs = []
    for q in range(floor, isqrt(limit - 1) + 1, 2):
        divisor = prime_factors(q)[0]
        if divisor < q:
            divisors.append(divisor)
            continue
        r = floor + (SURVIVOR * pow(q, -1, MODULUS) - floor) % MODULUS
        if r < q or q * r >= limit:
            divisors.append(0)
            continue
        divisor = prime_factors(r)[0]
        if divisor < r:
            divisors.append(divisor)
            continue
        divisors.append(0)
        index = (6263 * r - 3) % (q - 1)
        modulus = q * q
        residue = sum(pow(i, index, modulus) for i in range(q)) % modulus
        pairs.append((q, r, index, modulus, residue))
    return divisors, pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('floor', type=int, help='certified odd floor for q and r')
    parser.add_argument('limit', type=int, help='exclusive bound on q*r')
    parser.add_argument('--witnesses', action='store_true',
                        help='print the divisor list instead of the modular-sum rows')
    args = parser.parse_args()
    floor, limit = args.floor, args.limit
    if floor <= 101 or floor % 2 == 0:
        parser.error('floor must be odd and above the largest prime divisor of 6262')
    if not floor * floor < limit <= floor * (floor + MODULUS):
        parser.error('limit must exceed floor² and force r < floor + 6262')
    divisors, pairs = scan(floor, limit)
    if args.witnesses:
        print(divisors)
    else:
        for row in pairs:
            print(*row, sep='\t')


if __name__ == '__main__':
    main()
