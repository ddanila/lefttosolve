"""Check the Gaussian coordinate residue condition for squarefree parameters."""

import argparse
from functools import lru_cache
from math import isqrt, prod


def smallest_prime_factors(limit):
    spf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] != p:
            continue
        for n in range(p * p, limit + 1, p):
            if spf[n] == n:
                spf[n] = p
    return spf


def factors_in_scope(n, spf):
    factors = []
    while n > 1:
        p = spf[n]
        n //= p
        if p % 8 != 1 or n % p == 0:
            return None
        factors.append(p)
    return factors


@lru_cache(maxsize=131_072)
def gaussian_prime(p):
    for y in range(1, isqrt(p // 2) + 1):
        x = isqrt(p - y * y)
        if x * x + y * y == p:
            return x, y, x * pow(y, -1, p) % p
    raise ValueError(f"{p} has no Gaussian prime representation")


def legendre_bit(n, p):
    residue = pow(n % p, (p - 1) // 2, p)
    assert residue in (1, p - 1)
    return int(residue == p - 1)


@lru_cache(maxsize=131_072)
def coefficient(p, q):
    a, b, _ = gaussian_prime(q)
    _, _, root = gaussian_prime(p)
    return legendre_bit(a + b * root, p), legendre_bit(q, p)


def compatible(factors):
    size = len(factors)
    augmented = 1 << size
    # The bit at position size is the affine right-hand side.
    pivots = {}
    for i, p in enumerate(factors):
        a, _, _ = gaussian_prime(p)
        rhs = legendre_bit(a, p)
        row = 0
        for j, q in enumerate(factors):
            if i == j:
                continue
            constant, slope = coefficient(p, q)
            rhs ^= constant
            if slope:
                row ^= (1 << i) | (1 << j)
        row |= rhs << size
        while row & (augmented - 1):
            pivot = (row & (augmented - 1)).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
        else:
            if row:
                return False
    return True


def direct(factors):
    for choices in range(1 << len(factors)):
        x, y = 1, 0
        for j, p in enumerate(factors):
            a, b, _ = gaussian_prime(p)
            if choices >> j & 1:
                b = -b
            x, y = x * a - y * b, x * b + y * a
        assert x * x + y * y == prod(factors)
        if all(pow(u % p, (p - 1) // 2, p) in (0, 1) for p in factors for u in (x, y)):
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper", type=int, default=600_000)
    args = parser.parse_args()
    if args.upper <= 10_000:
        parser.error("--upper must be greater than 10000")
    spf = smallest_prime_factors(args.upper)
    counts = {}
    for n in range(10_001, args.upper + 1):
        factors = factors_in_scope(n, spf)
        if factors is None:
            continue
        # A prime alone passes by quadratic reciprocity and (2/p) = 1.
        permitted = len(factors) == 1 or compatible(factors)
        if args.upper <= 600_000:
            assert permitted == direct(factors), n
        record = counts.setdefault(len(factors), [0, 0, 0, 0])
        record[0] += 1
        record[1] += not permitted
        if n % 16 == 1:
            record[2] += 1
            record[3] += not permitted
    print("primes candidates excluded b_mod_16_eq_1 excluded_mod_16_eq_1")
    for degree, record in sorted(counts.items()):
        print(degree, *record)


if __name__ == "__main__":
    main()
