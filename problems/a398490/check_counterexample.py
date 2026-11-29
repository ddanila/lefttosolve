"""Verify the finite certificates for a(20119349125) = 153."""

import argparse
import subprocess
from fractions import Fraction
from math import isqrt

from check_gaussian import generator, grid_gap_columns
from check_quadratic_fields import primitive_chord_data, prime_vectors

PRIMES = (5, 17, 181)
POWERS = (3, 3, 2)


def squarefree_part(value):
    for divisor in range(2, isqrt(value) + 1):
        square = divisor**2
        while value % square == 0:
            value //= square
    return value


def verify_gaussian():
    columns = grid_gap_columns([generator(prime) for prime in PRIMES], POWERS)
    weights = (91, 48, 142, 153)
    assert all(sum(a * b for a, b in zip(weights, column)) >= 2 for column in columns)
    witness = (((0, 3, -1, 0), 50), ((-2, -3, -2, 4), 39),
               ((3, -2, 2, -3), 45), ((-3, 3, 2, -1), 19))
    assert all(column in columns for column, _ in witness)
    assert sum(count for _, count in witness) == 153
    assert tuple(sum(column[i] * count for column, count in witness)
                 for i in range(4)) == (0, 0, 0, 2)


def verify_fields(enumerator):
    output = subprocess.check_output([enumerator], text=True)
    norms = tuple(map(int, output.splitlines()[-1].split()))
    assert norms == (5, 17, 25)
    candidates = {squarefree_part(4 * norm**2 - a**2)
                  for norm in norms for a in range(2 * norm)}
    fields = {d for d in candidates if d != 1
              and all(pow(-d % prime, (prime - 1) // 2, prime) == 1 for prime in PRIMES)}
    # Integral approximations to the optimizer's proposed weights.
    weights = {
        59: (-6, 267, 661, 5732),
        154: (-74, -119, 456, 9549),
        219: (304, -43, 97, 15915),
        429: (-122, -145, -192, 22282),
        1131: (-113, -154, 56, 5730),
        2211: (-170, 218, -41, 1932),
        2491: (366, 413, 145, 4463),
    }
    assert fields == weights.keys()
    for d in sorted(fields):
        *prime_weights, angle_weight = weights[d]
        chords = primitive_chord_data(d, (2, *PRIMES), (1, *POWERS))
        scores = []
        for vector, ratio in prime_vectors(d, (2, *PRIMES), chords):
            prime_score = sum(a * b for a, b in zip(prime_weights, vector))
            lower = ratio + ratio**3 / 6 + 3 * ratio**5 / 40
            scores.append(prime_score + angle_weight * lower)
            scores.append(-prime_score + Fraction(3, 2) * angle_weight)
        assert angle_weight > 0 and min(scores) > 0
        upper = Fraction(22, 7) * angle_weight / min(scores)
        assert upper < 153
        print(f"d={d} has at most {int(upper)} sides")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("enumerator", help="compiled short_relation_norms.cpp binary")
    args = parser.parse_args()
    verify_gaussian()
    verify_fields(args.enumerator)
    print("All finite certificates passed.")
