#!/usr/bin/env python3
"""Numerically screen the two affine families for the larger aligned pair."""

import argparse
from hashlib import sha256

from flint import fmpq, fmpz

from screen_6263_power_cofactors import BERNOULLI_DIGEST, MODULUS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, help='inclusive bound on the larger prime r')
    limit = parser.parse_args().limit
    if limit < 1:
        parser.error('limit must be positive')
    numerator = fmpq.bernoulli(6260).numerator
    if sha256(str(numerator).encode()).hexdigest() != BERNOULLI_DIGEST:
        raise ValueError('unexpected numerator for B_6260')
    # Factor6263Aligned.lean gives these two formulas and requires r to
    # divide the Bernoulli numerator whenever the larger pair is aligned.
    counts = [0, 0]
    hits = []
    for parameter in range(3288, (limit - 1) // 6263 + 1, MODULUS):
        larger = 6263 * parameter + 1
        if not fmpz(larger).is_prime():
            continue
        for index, coefficient in enumerate((3131, 6262)):
            smaller = coefficient * parameter + 1
            if fmpz(smaller).is_prime():
                counts[index] += 1
                if numerator % larger == 0:
                    hits.append((smaller, larger))
    print('Limit', limit, 'prime pairs by family', counts, 'Bernoulli survivors', hits)


if __name__ == '__main__':
    main()
