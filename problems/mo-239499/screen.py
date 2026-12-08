#!/usr/bin/env python3
"""Count prime factors surviving the order filters for MO 239499."""
import argparse
from array import array
from math import isqrt


def prime_factors(number, smallest):
    while number > 1:
        prime = smallest[number]
        yield prime
        while number % prime == 0:
            number //= prime


def screen(limit):
    smallest = array('I', range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if smallest[prime] == prime:
            for multiple in range(prime * prime, limit + 1, prime):
                if smallest[multiple] == multiple:
                    smallest[multiple] = prime

    order_only = full = 0
    # If p divides n² + 4, then (n/2)² = -1 modulo the odd prime p.
    for prime in range(5, limit + 1, 4):
        if smallest[prime] != prime:
            continue
        order = prime - 1
        for factor in prime_factors(order, smallest):
            while order % factor == 0 and pow(2, order // factor, prime) == 1:
                order //= factor
        if order % 8 != 4:
            continue
        order_only += 1
        odd_part = order // 4
        if odd_part % 9 and all(factor % 3 != 2 for factor in prime_factors(odd_part, smallest)):
            full += 1
    return order_only, full


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    args = parser.parse_args()
    order_only, full = screen(args.limit)
    print(f'Primes up to {args.limit}: {order_only} survive the 2-adic test, '
          f'{full} also survive the n² + 3 test.')
