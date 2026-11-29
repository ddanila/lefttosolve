"""Certify Gaussian polygon maxima using integer witnesses and rational bounds."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def generator(prime):
    for b in range(1, isqrt(prime) + 1):
        a = isqrt(prime - b * b)
        if a > b and a * a + b * b == prime:
            return a * a - b * b, 2 * a * b
    raise ValueError(f"no first-quadrant generator for {prime}")


def quadrant_rotation(exponents, generators):
    real, imag, offset = 1, 0, 0
    for exponent, (a, b) in zip(exponents, generators):
        for _ in range(exponent):
            real, imag = real * a - imag * b, real * b + imag * a
            if real <= 0:
                real, imag = imag, -real
                offset -= 1
    assert real > 0 and imag >= 0
    return Fraction(imag, real), offset


def grid_gap_columns(generators, powers):
    """Return the normalized angle columns for consecutive grid points."""
    points = []
    for vector in product(*(range(power + 1) for power in powers)):
        slope, offset = quadrant_rotation(vector, generators)
        points.append((slope, offset, vector))
    points.sort()
    assert all(a[0] < b[0] for a, b in zip(points, points[1:]))
    columns = []
    for index, (_, offset, vector) in enumerate(points):
        _, next_offset, next_vector = points[(index + 1) % len(points)]
        difference = tuple(b - a for a, b in zip(vector, next_vector))
        columns.append((*difference, next_offset - offset + (index + 1 == len(points))))
    return list(dict.fromkeys(columns))


def semicircle_certificate(generators, powers):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, linprog, milp

    columns = grid_gap_columns(generators, powers)
    matrix = np.asarray(columns, dtype=int).T
    target = [0] * len(powers) + [1]
    objective = -np.ones(len(columns))
    relaxation = linprog(objective, A_eq=matrix, b_eq=target, method="highs")
    if not relaxation.success:
        return None
    dual = tuple(Fraction(float(-x)).limit_denominator(10_000)
                 for x in relaxation.eqlin.marginals)
    if any(sum(a * b for a, b in zip(dual, column)) < 1 for column in columns):
        return None
    optimum = dual[-1]
    if optimum.denominator != 1:
        return None
    witness = milp(objective, integrality=np.ones(len(columns)),
                   bounds=Bounds(0, np.inf),
                   constraints=LinearConstraint(matrix, target, target))
    if not witness.success:
        return None
    counts = [round(float(x)) for x in witness.x]
    if min(counts) < 0 or sum(counts) != optimum:
        return None
    column_sum = [sum(n * column[i] for n, column in zip(counts, columns))
                  for i in range(len(target))]
    if column_sum != target:
        return None
    return 2 * int(optimum)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, choices=(2, 3, 4), default=2)
    parser.add_argument("--max-power", type=int, choices=range(1, 5), default=3)
    args = parser.parse_args()
    certified = 0
    total = 0
    for primes in combinations((5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101), args.rank):
        generators = [generator(p) for p in primes]
        for powers in product(range(1, args.max_power + 1), repeat=args.rank):
            total += 1
            if semicircle_certificate(generators, powers) is None:
                print(f"uncertified {primes=} {powers=}")
            else:
                certified += 1
    print(f"certified {certified}/{total}")
