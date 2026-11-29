"""Enumerate primitive chords in selected non-Gaussian fields."""

import argparse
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


def primitive_chord_data(d, primes, powers):
    """Return all reduced chord ratios a/M with a²+d b²=M² and gcd(a,b)=1."""
    chords = set()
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
                        chords.add((chord, complement, denominator, exponents))
                previous, chord = chord, previous % chord
    return chords


def primitive_chords(d, primes, powers):
    return {Fraction(chord, denominator)
            for chord, _, denominator, _ in primitive_chord_data(d, primes, powers)}


def sqrt_minus_two_generator(prime):
    for b in range(1, isqrt(prime // 2) + 1):
        a = isqrt(prime - 2 * b * b)
        if a * a + 2 * b * b == prime:
            return a * a - 2 * b * b, 2 * a * b
    raise ValueError(f"no norm-{prime} element in the order of square root of -2")


def sqrt_minus_two_columns(primes, powers):
    """Associate the chord ratios with their exact angle columns."""
    generators = [sqrt_minus_two_generator(prime) for prime in primes]
    for vector in product(*(range(-power, power + 1) for power in powers)):
        if not any(vector):
            continue
        real, imag, offset, denominator = 1, 0, 0, 1
        for prime, exponent, (a, b) in zip(primes, vector, generators):
            if exponent < 0:
                a = -a
                offset -= exponent
            for _ in range(abs(exponent)):
                real, imag = real * a - 2 * imag * b, real * b + imag * a
                denominator *= prime
                if imag < 0:
                    real, imag = -real, -imag
                    offset -= 1
        if real > 0 and imag > 0:
            yield Fraction(real, denominator), (*(-exponent for exponent in vector), 1 - 2 * offset)


def check_sqrt_minus_two_bound():
    primes = (17, 89, 97)
    powers = (4, 4, 4)
    ratios_and_columns = list(sqrt_minus_two_columns(primes, powers))
    ratios = {ratio for ratio, _ in ratios_and_columns}
    assert len(ratios) == len(ratios_and_columns)
    assert ratios == primitive_chords(2, (2, *primes), (1, *powers))
    weights = (80, 32, 110, 83)
    for _, column in ratios_and_columns:
        score = sum(weight * entry for weight, entry in zip(weights, column))
        # Replacing a minor angle by its major arc changes the score to 166-score.
        assert 1 <= score <= 165
    return 2 * weights[-1]


def prime_vectors(d, primes, chords):
    orientations = [next(iter(roots_prime_power(d, prime, 1)), 0) for prime in primes[1:]]
    for chord, complement, denominator, powers in chords:
        vector = tuple(
            power if (chord + complement * root) % prime == 0 else -power
            for prime, root, power in zip(primes[1:], orientations, powers[1:])
        )
        yield vector, Fraction(chord, denominator)


def rank_at_most_one(vectors):
    direction = next((vector for vector, _ in vectors if any(vector)), None)
    if direction is None:
        return True
    axis = next(index for index, value in enumerate(direction) if value)
    return all(value * direction[axis] == component * vector[axis]
               for vector, _ in vectors for value, component in zip(vector, direction))


def balance_bound(d, primes, chords):
    # The optimizer proposes weights. The certificate below verifies them exactly.
    from scipy.optimize import linprog

    vectors = list(prime_vectors(d, primes, chords))
    if rank_at_most_one(vectors):
        return 12 * max(1, *(abs(value) for vector, _ in vectors for value in vector))

    columns = []
    for vector, ratio in vectors:
        lower = ratio + ratio**3 / 6 + 3 * ratio**5 / 40
        columns.append((*vector, lower))
        columns.append((*(-value for value in vector), Fraction(3, 2)))

    dimension = len(primes)
    result = linprog(
        [0] * (dimension - 1) + [1],
        A_ub=[[-float(value) for value in column] for column in columns],
        b_ub=[-1] * len(columns),
        bounds=[(None, None)] * (dimension - 1) + [(0, None)],
        method="highs",
    )
    if not result.success:
        return None
    weights = [Fraction(float(value)).limit_denominator(10_000) for value in result.x]
    minimum = min(sum(weight * entry for weight, entry in zip(weights, column))
                  for column in columns)
    if minimum <= 0 or weights[-1] <= 0:
        return None
    return Fraction(22, 7) * weights[-1] / minimum


def scan_fields(primes, powers, target, limit, use_balance):
    squarefree = bytearray(b"\1") * (limit + 1)
    for base in range(2, isqrt(limit) + 1):
        square = base**2
        squarefree[square::square] = bytes(limit // square)
    tested = 0
    unresolved = []
    for d in range(2, limit + 1):
        if not squarefree[d] or d == 2:
            continue
        split_count = sum(pow(-d % prime, (prime - 1) // 2, prime) == 1
                          for prime in primes[1:])
        if split_count < 2:
            continue
        tested += 1
        chords = primitive_chord_data(d, primes, powers)
        if chords:
            shortest = min(Fraction(chord, denominator) for chord, _, denominator, _ in chords)
            if Fraction(22, 7) // shortest >= target:
                bound = balance_bound(d, primes, chords) if use_balance else None
                if bound is None or bound >= target:
                    unresolved.append(d)
        roots_prime_power.cache_clear()
    return tested, unresolved


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--balance", action="store_true")
    args = parser.parse_args()
    fields = (2, 3, 5, 6, 7, 10, 11, 13, 15, 19, 23, 31, 43, 67, 163)
    cases = (
        ((2, 5, 17, 181), (1, 3, 3, 2), 153),
        ((2, 5, 41, 61), (1, 3, 4, 3), 277),
        ((2, 17, 89, 97), (1, 4, 4, 4), 425),
    )
    for primes, powers, target in cases:
        if args.limit is not None:
            tested, unresolved = scan_fields(primes, powers, target, args.limit, args.balance)
            print(f"{primes[1:]} {tested=} unresolved={len(unresolved)}")
            print("Fields requiring an angle relation bound:", *unresolved)
            continue
        for d in fields:
            ratios = primitive_chords(d, primes, powers)
            if ratios:
                shortest = min(ratios)
                upper = Fraction(22, 7) // shortest
                print(f"{primes[1:]} {d=} {len(ratios)=} {shortest=} {upper=}")
    print(f"Three-prime d=2 relation bound: {check_sqrt_minus_two_bound()} sides")
