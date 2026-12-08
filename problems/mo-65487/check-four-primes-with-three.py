"""Exact box search for four primes with a prescribed positive exponent of 3."""

import argparse
from fractions import Fraction
from functools import cache
from math import isqrt, prod


@cache
def next_prime(value):
    candidate = value + 1
    while any(candidate % divisor == 0 for divisor in range(2, isqrt(candidate) + 1)):
        candidate += 1
    return candidate


@cache
def geometric(prime, exponent):
    if prime is None:
        return Fraction(1)
    if exponent is None:
        return Fraction(prime, prime - 1)
    power = prime ** (2 * exponent)
    return Fraction(prime * power - 1, (prime - 1) * power)



@cache
def sigma_residues(prime, exponent):
    units = (1, 2, 4, 5, 7, 8)
    primes = units if prime is None else (prime,)
    exponents = range(9) if exponent is None else (exponent,)
    return {
        sum(pow(p, j, 9) for j in range(2 * a + 1)) % 9
        for p in primes for a in exponents
    }


def passes_mod_nine(prime_max, exponent_max):
    products = {1}
    for p, a in zip(prime_max[1:], exponent_max[1:]):
        residues = sigma_residues(None if p is None else p % 9, None if a is None else a % 9)
        products = {x * y % 9 for x in products for y in residues}
    return 6 in products


def ordered_minima(prime_box):
    minima = []
    for lower, upper in prime_box:
        if minima:
            lower = max(lower, next_prime(minima[-1]))
        if upper is not None and lower > upper:
            return None
        minima.append(lower)
    return minima



def finish_largest_prime(primes, exponents, prime_bounds, exponent_bounds):
    """Return the sole possible last factor after the first three are fixed."""
    n_squared = prod(p ** (2 * a) for p, a in zip(primes, exponents))
    divisor_sum = prod((p ** (2 * a + 1) - 1) // (p - 1) for p, a in zip(primes, exponents))
    deficit = 3 * n_squared - 2 * divisor_sum
    if deficit <= 0:
        return None
    candidate = (3 * n_squared - 1) // deficit
    prime_min, prime_max = prime_bounds
    if candidate < prime_min or (prime_max is not None and candidate != prime_max):
        return None
    power, remainder = divmod(2 * divisor_sum + 3 * (candidate - 1),
                              3 * n_squared - deficit * candidate)
    if remainder:
        return None
    exponent = 0
    while power > 1 and power % (candidate * candidate) == 0:
        power //= candidate * candidate
        exponent += 1
    exp_min, exp_max = exponent_bounds
    if power == 1 and exponent >= exp_min and (exp_max is None or exponent <= exp_max):
        if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            return (*zip(primes, exponents), (candidate, exponent))
    return None


def search(exponent_of_three):
    scale = 3 ** (2 * exponent_of_three + 1)
    q = next_prime(scale)
    r = next_prime(q)
    t = next_prime(r)
    pending = [(((3, 3), (q, None), (r, None), (t, None)),
                ((exponent_of_three, exponent_of_three), *((1, None),) * 3))]
    nodes = 0
    hits = []
    while pending:
        prime_box, exponent_box = pending.pop()
        nodes += 1
        prime_min = ordered_minima(prime_box)
        if prime_min is None:
            continue
        _, prime_max = zip(*prime_box)
        exp_min, exp_max = zip(*exponent_box)
        if not passes_mod_nine(prime_max, exp_max):
            continue
        lower = 2 * prod(map(geometric, prime_max, exp_min)) - 3 - Fraction(
            3, prod(p ** (2 * a) for p, a in zip(prime_min, exp_min))
        )
        upper = 2 * prod(map(geometric, prime_min, exp_max)) - 3
        if None not in prime_max and None not in exp_max:
            upper -= Fraction(3, prod(p ** (2 * a) for p, a in zip(prime_max, exp_max)))
        if lower > 0 or upper < 0:
            continue

        if None not in prime_max[:-1] and None not in exp_max[:-1]:
            hit = finish_largest_prime(prime_min[:-1], exp_min[:-1],
                                       (prime_min[-1], prime_max[-1]), exponent_box[-1])
            if hit is not None:
                hits.append(hit)
            continue

        open_axes = []
        for i, (p, a) in enumerate(zip(prime_min, exp_min)):
            if prime_max[i] is None:
                open_axes.append((geometric(p, a) - 1, i, True))
            if exp_max[i] is None:
                open_axes.append((geometric(p, None) - geometric(p, a), i, False))
        # On an infinite branch, each repeatedly split axis would have
        # vanishing width. A bounded open axis with positive width cannot starve.
        _, i, is_prime_axis = max(open_axes)
        bounds = prime_box if is_prime_axis else exponent_box
        value = prime_min[i] if is_prime_axis else exp_min[i]
        fixed = list(bounds)
        fixed[i] = (value, value)
        tail = list(bounds)
        tail[i] = (next_prime(value) if is_prime_axis else value + 1, None)
        for option in (tail, fixed):
            pending.append((tuple(option), exponent_box) if is_prime_axis else (prime_box, tuple(option)))
    return nodes, hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exponent_of_three', type=int)
    args = parser.parse_args()
    if args.exponent_of_three < 1:
        parser.error('the exponent of three must be positive')
    nodes, hits = search(args.exponent_of_three)
    print(f'Checked {nodes} boxes. Solutions: {hits}')
    return int(bool(hits))


if __name__ == '__main__':
    raise SystemExit(main())
