#!/usr/bin/env python3
"""Propose divisor witnesses and modular-sum inputs for the 6263·q·r branch."""

import argparse
from math import isqrt

from generate_prime_range import prime_factors

MODULUS = 6262
SURVIVOR = 3289


def first_partner(floor, q):
    return floor + (SURVIVOR * pow(q, -1, MODULUS) - floor) % MODULUS


def scan(floor, limit):
    """Scan q ≤ r with q*r < limit, using the partner's residue class."""
    divisors = []
    pairs = []
    for q in range(floor, isqrt(limit - 1) + 1, 2):
        divisor = prime_factors(q)[0]
        if divisor < q:
            divisors.append(divisor)
            continue
        first = first_partner(floor, q)
        witness = 0
        for r in range(first, (limit - 1) // q + 1, MODULUS):
            if r < q:
                continue
            divisor = prime_factors(r)[0]
            if divisor < r:
                witness = divisor
                continue
            index = (6263 * r - 3) % (q - 1)
            modulus = q * q
            residue = sum(pow(i, index, modulus) for i in range(q)) % modulus
            pairs.append((q, r, index, modulus, residue))
        divisors.append(witness)
    return divisors, pairs


def slot_witnesses(floor, limit, slots):
    """Yield the smaller factor and a proper divisor witness per partner slot."""
    for q in range(floor, isqrt(limit - 1) + 1, 2):
        divisor = prime_factors(q)[0]
        if divisor < q:
            yield (q, *([divisor] * slots))
            continue
        first = first_partner(floor, q)
        witnesses = []
        for r in range(first, first + MODULUS * slots, MODULUS):
            divisor = prime_factors(r)[0] if q <= r and q * r < limit else r
            witnesses.append(divisor if divisor < r else 0)
        yield (q, *witnesses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('floor', type=int, help='certified odd floor for q and r')
    parser.add_argument('limit', type=int, help='exclusive bound on q*r')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--witnesses', action='store_true',
                        help='print the divisor list for a single partner slot')
    output.add_argument('--slot-witnesses', type=int, metavar='SLOTS',
                        help='print q and one divisor witness for each partner slot')
    args = parser.parse_args()
    floor, limit = args.floor, args.limit
    if floor <= 101 or floor % 2 == 0:
        parser.error('floor must be odd and above the largest prime divisor of 6262')
    if limit <= floor * floor:
        parser.error('limit must exceed floor²')
    if args.witnesses and limit > floor * (floor + MODULUS):
        parser.error('--witnesses requires a bound forcing r < floor + 6262')
    if args.slot_witnesses is not None:
        slots = args.slot_witnesses
        if slots < 1 or limit > floor * (floor + MODULUS * slots):
            parser.error('the requested slots must cover the entire product bound')
        for row in slot_witnesses(floor, limit, slots):
            print(*row, sep='\t')
        return
    divisors, pairs = scan(floor, limit)
    if args.witnesses:
        print(divisors)
    else:
        for row in pairs:
            print(*row, sep='\t')


if __name__ == '__main__':
    main()
