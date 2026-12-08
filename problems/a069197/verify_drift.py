"""Verify the stationary law and the eight-step lower log growth in A069197."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


STATES = [(a, b) for a in range(6) for b in range(6) if gcd(gcd(a, b), 6) == 1]
STATIONARY = dict(zip(STATES, map(lambda weight: Fraction(weight, 870), (
    19, 19, 19, 86, 30, 24, 62, 57, 72, 10, 22, 22,
    12, 12, 22, 22, 10, 72, 19, 57, 62, 24, 30, 86,
))))


def successors(state):
    a, b = state
    divisor = 3 if (a + b) % 3 == 0 else 2 if (a + b) % 2 == 0 else 1
    return divisor, [(b, c) for c in range(6) if (divisor * c - a - b) % 6 == 0]


def block_paths(start, steps):
    paths = defaultdict(Fraction)

    def visit(state, matrix, denominator, remaining):
        a, b, c, d = matrix
        if remaining == 0:
            multiplier = Fraction(min(a + c, b + d), denominator)
            paths[state, multiplier] += Fraction(1, denominator)
            return
        divisor, targets = successors(state)
        for target in targets:
            visit(target, (divisor * c, divisor * d, a + c, b + d),
                  denominator * divisor, remaining - 1)

    visit(start, (1, 0, 0, 1), 1, steps)
    return paths


def verify_exponential_bound():
    # A positive test vector in lexicographic state order.
    vector = dict(zip(STATES, (
        5625, 5625, 4844, 8005, 10000, 7557, 6614, 9072,
        9653, 6640, 5786, 8476, 5176, 5176, 8476, 5786,
        6640, 9653, 4844, 9072, 6614, 7557, 10000, 8005,
    )))
    scale = 100_000
    for start in STATES:
        weighted_sum = Fraction()
        for (target, multiplier), mass in block_paths(start, 8).items():
            upper = Fraction(
                isqrt(scale * scale * multiplier.denominator // multiplier.numerator) + 1,
                scale,
            )
            weighted_sum += mass * upper * vector[target]
        assert weighted_sum <= Fraction(24, 25) * vector[start]
    assert Fraction(max(vector.values()), min(vector.values())) < Fraction(21, 10)
    assert Fraction(24, 25) ** 2 * Fraction(21, 20) < Fraction(99, 100) ** 2


def log_between_one_and_two(value):
    # log(value) = 2 atanh(z), with z between zero and one third.
    z = (value - 1) / (value + 1)
    lower = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(10))
    return lower, lower + 2 * z ** 21 / (21 * (1 - z * z))


def log_bounds(value):
    scale = 0
    while value < 1:
        value *= 2
        scale -= 1
    while value > 2:
        value /= 2
        scale += 1
    lower, upper = log_between_one_and_two(value)
    log_two_lower, log_two_upper = log_between_one_and_two(Fraction(2))
    bounds = sorted((scale * log_two_lower, scale * log_two_upper))
    return lower + bounds[0], upper + bounds[1]


def mean_bounds(steps):
    masses = defaultdict(Fraction)
    for start, weight in STATIONARY.items():
        for (_, multiplier), mass in block_paths(start, steps).items():
            masses[multiplier] += weight * mass
    assert sum(masses.values()) == 1
    lower = upper = Fraction()
    for multiplier, mass in masses.items():
        log_lower, log_upper = log_bounds(multiplier)
        lower += mass * log_lower
        upper += mass * log_upper
    return lower, upper


if __name__ == '__main__':
    incoming = defaultdict(Fraction)
    for state, mass in STATIONARY.items():
        divisor, targets = successors(state)
        assert len(targets) == divisor
        for target in targets:
            incoming[target] += mass / divisor
    assert dict(incoming) == STATIONARY
    assert sum(STATIONARY.values()) == 1
    assert mean_bounds(2)[1] < Fraction(-15, 100)
    assert mean_bounds(8)[0] > Fraction(20, 100)
    verify_exponential_bound()
    print('Stationarity verified. Two-step drift < -0.15; eight-step drift > 0.20.')
    print('Eight-step weighted kernel bound verified: 24/25.')
