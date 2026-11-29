"""Enumerate primitive chords in selected non-Gaussian fields."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, prod


@cache
def roots_prime_power(d, prime, exponent):
    roots = [0]
    base = 1
    for _ in range(exponent):
        modulus = base * prime
        candidates = (root + digit * base for root in roots for digit in range(prime))
        roots = [candidate for candidate in candidates if (candidate**2 + d) % modulus == 0]
        base = modulus
    return roots


def square_roots(d, primes, powers):
    roots = [0]
    modulus = 1
    for prime, power in zip(primes, powers):
        if not power:
            continue
        next_modulus = prime ** (2 * power)
        inverse = pow(modulus, -1, next_modulus)
        roots = [left + modulus * ((right - left) * inverse % next_modulus)
                 for left in roots for right in roots_prime_power(d, prime, 2 * power)]
        modulus *= next_modulus
    return roots


def primitive_chords(d, primes, powers):
    """Return all reduced chord ratios a/M with a²+d b²=M² and gcd(a,b)=1."""
    ratios = set()
    for exponents in product(*(range(power + 1) for power in powers)):
        denominator = prod(prime ** power for prime, power in zip(primes, exponents))
        norm = denominator**2
        for root in square_roots(d, primes, exponents):
            previous, chord = norm, root
            while chord:
                if chord < denominator:
                    square, remainder = divmod(norm - chord**2, d)
                    complement = isqrt(square)
                    if not remainder and complement**2 == square and gcd(chord, complement) == 1:
                        ratios.add(Fraction(chord, denominator))
                previous, chord = chord, previous % chord
    return ratios


if __name__ == "__main__":
    fields = (2, 3, 5, 6, 7, 10, 11, 13, 15, 19, 23, 31, 43, 67, 163)
    cases = (((2, 5, 41, 61), (1, 3, 4, 3)), ((2, 17, 89, 97), (1, 4, 4, 4)))
    for primes, powers in cases:
        for d in fields:
            ratios = primitive_chords(d, primes, powers)
            if ratios:
                shortest = min(ratios)
                upper = Fraction(22, 7) // shortest
                print(f"{primes[1:]} {d=} {len(ratios)=} {shortest=} {upper=}")
