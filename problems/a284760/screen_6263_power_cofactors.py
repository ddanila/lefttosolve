#!/usr/bin/env python3
"""Screen prime bases of power cofactors at 6263 using python-flint."""

import argparse
from hashlib import sha256
from math import gcd, isqrt

from flint import fmpq

MODULUS = 6262
BERNOULLI_DIGEST = '1ff52f4a05510c783bcd78255f977063ce74b9a7c32cd893859082ae0a6f5964'


def sieve_primes(limit):
    marked = bytearray(b'\x01') * (limit + 1)
    marked[:2] = b'\x00\x00'
    for prime in range(2, isqrt(limit) + 1):
        if marked[prime]:
            marked[prime * prime::prime] = bytes((limit - prime * prime) // prime + 1)
    return [prime for prime in range(2, limit + 1) if marked[prime]]


def progression_primes(residue, first, last, inverses):
    start = (first - residue + MODULUS - 1) // MODULUS
    stop = (last - residue) // MODULUS + 1
    marked = bytearray(b'\x01') * (stop - start)
    for prime, inverse in inverses:
        lower = max(start, (prime * prime - residue + MODULUS - 1) // MODULUS)
        index = lower + (-residue * inverse - lower) % prime - start
        if index < len(marked):
            marked[index::prime] = bytes((len(marked) - 1 - index) // prime + 1)
    return (MODULUS * index + residue for index, prime in enumerate(marked, start) if prime)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    args = parser.parse_args()
    if not 6263 < args.first <= args.last:
        parser.error('require 6263 < first <= last')
    # Factor6263Powers.lean certifies precisely these generator residues.
    residues = sorted({pow(3289, exponent, MODULUS) for exponent in range(60)
                       if gcd(exponent, 60) == 1})
    inverses = [(prime, pow(MODULUS, -1, prime)) for prime in sieve_primes(isqrt(args.last))
                if gcd(prime, MODULUS) == 1]
    numerator = fmpq.bernoulli(6260).numerator
    if sha256(str(numerator).encode()).hexdigest() != BERNOULLI_DIGEST:
        raise ValueError('unexpected numerator for B_6260')
    checked = 0
    hits = []
    for residue in residues:
        count = 0
        for prime in progression_primes(residue, args.first, args.last, inverses):
            count += 1
            if numerator % prime == 0:
                hits.append(prime)
        checked += count
        print(residue, count, hits, flush=True)
    print('Limit', args.last, 'checked', checked, 'candidates', hits)


if __name__ == '__main__':
    main()
