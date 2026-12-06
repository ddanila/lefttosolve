#!/usr/bin/env python3
"""Numerically screen the admissible prime-cube classes using python-flint."""

import argparse
from math import gcd

from flint import nmod_poly

from generate_prime_range import prime_factors
from screen_6263_power_cofactors import sieve_primes


# Lean verifies shortBernoulliIndex_gcd_twice_9803_sq in PrimeBatch9800.lean.
EXCEPTIONAL_PRIME = 6263
VERIFIED_PRIME_FLOOR = 9803
GCD_FILTER_LIMIT = 2 * VERIFIED_PRIME_FLOOR ** 2


def passes_verified_gcd_filter(prime, index):
    common = gcd(index + 3, prime - 1)
    if common in (1, EXCEPTIONAL_PRIME):
        return True
    if common % EXCEPTIONAL_PRIME == 0:
        common //= EXCEPTIONAL_PRIME
    return common >= VERIFIED_PRIME_FLOOR and prime_factors(common) == [common]


def square_survivors(prime):
    """Use the chirp convolution to test all admissible classes modulo p²."""
    half = (prime - 1) // 2
    modulus = prime**2
    factors = set(prime_factors(prime - 1))
    generator = next(g for g in range(2, prime)
                     if all(pow(g, (prime - 1) // q, prime) != 1 for q in factors))
    root = pow(generator, 2 * prime, modulus)
    inverse_root = pow(root, -1, modulus)
    left = [0] * half
    right = [0] * (2 * half - 1)
    residue = chirp = step = inverse = inverse_step = 1
    for i in range(len(right)):
        right[i] = chirp
        if i < half:
            weight = pow(residue, 3 * (prime - 1), modulus)
            weight += pow(prime - residue, 3 * (prime - 1), modulus)
            left[half - 1 - i] = weight * inverse % modulus
            residue = residue * generator % prime
            inverse = inverse * inverse_step % modulus
            inverse_step = inverse_step * inverse_root % modulus
        chirp = chirp * step % modulus
        step = step * root % modulus
    product = nmod_poly(left, modulus) * nmod_poly(right, modulus)
    period = prime * (prime - 1)
    for j in range(half):
        if product[half - 1 + j] == 0:
            yield (3 * (prime - 1) + 2 * j * prime) % period


def passes_cube_test(prime, exponent):
    """Check the direct cube sum and its linear change over a square period."""
    square = prime**2
    cube = prime**3
    values = [pow(x, exponent, cube) for x in range(1, prime)]
    total = sum(values)
    if total % square:
        raise ArithmeticError(f'convolution mismatch at prime {prime}, exponent {exponent}')
    period = prime * (prime - 1)
    change = sum((value % prime) * ((pow(x, period, cube) - 1) // square)
                 for x, value in enumerate(values, 1))
    if change % prime:
        raise ArithmeticError(f'nonzero cube lift at prime {prime}, exponent {exponent}')
    return total % cube == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('--gcd-filter', action='store_true',
                        help=f'skip cube checks using the verified gcd restriction through {GCD_FILTER_LIMIT}')
    args = parser.parse_args()
    if not 5 <= args.first <= args.last:
        parser.error('require 5 <= first <= last')
    if args.gcd_filter and args.last > GCD_FILTER_LIMIT:
        parser.error(f'--gcd-filter requires last <= {GCD_FILTER_LIMIT}')
    classes = shortlisted = compatible = middle = checked = hits = gcd_rejected = 0
    for prime in sieve_primes(args.last):
        if prime < args.first:
            continue
        checked += 1
        classes += (prime - 1) // 2
        for exponent in square_survivors(prime):
            shortlisted += 1
            index = exponent % (prime - 1)
            match = (exponent - 20599004) % gcd(prime * (prime - 1), 6263 * 6262) == 0
            compatible += match
            gcd_match = gcd(index + 3, prime - 1) == gcd(6263, prime - 1)
            shared_match = (index + 3 - 3289) % gcd(prime - 1, 6262) == 0
            middle += match and gcd_match and shared_match
            if args.gcd_filter and not passes_verified_gcd_filter(prime, index):
                gcd_rejected += 1
                continue
            if passes_cube_test(prime, exponent):
                hits += 1
                print('Survivor', prime, index, exponent, 'compatible', match, flush=True)
        if checked % 128 == 0:
            print('Through', prime, 'classes', classes, 'shortlisted', shortlisted,
                  'compatible', compatible, 'middle', middle, 'hits', hits, flush=True)
    print('Interval', args.first, args.last, 'primes', checked, 'classes', classes,
          'shortlisted', shortlisted, 'compatible', compatible, 'middle', middle, 'hits', hits)
    if args.gcd_filter:
        print('Verified gcd filter rejected', gcd_rejected, 'square survivors before cube checks')


if __name__ == '__main__':
    main()
