"""Generate the affine candidates used in the stride-eight argument."""

from fractions import Fraction
from itertools import product
from math import gcd


STRIDE = 8


def patterns(first_phase, length):
    options = []
    for phase in range(first_phase, first_phase + length):
        common = gcd(STRIDE, phase)
        options.append([d for d in range(1, common + 1) if common % d == 0])
    return product(*options)


def reset_free_candidates():
    for divisors in patterns(1, STRIDE):
        multiplier = 1
        index_sum = 0
        add_sum = 0
        for phase, divisor in enumerate(divisors, 1):
            if divisor == 1:
                index_sum += multiplier * phase
                add_sum += multiplier
            else:
                multiplier *= divisor
        if multiplier == 1:
            continue
        slope = Fraction(STRIDE * add_sum, multiplier - 1)
        if slope.denominator != 1:
            continue
        offset_slope = Fraction(add_sum, multiplier - 1)
        offset = Fraction(index_sum - multiplier * slope, multiplier - 1)
        if divisors[-1] == 1:
            yield divisors, slope, offset_slope, offset
            continue
        for intercept in (-1, 1):
            r = (intercept - offset) / offset_slope
            if r.denominator == 1 and r >= 4:
                yield divisors, slope, r, intercept


def reset_candidates():
    for phase in range(STRIDE):
        for divisors in patterns(phase + 1, STRIDE - 1):
            # Before the reset at n, model the input as an affine function of n.
            # The constant part is c_weight*c + r_weight*R - distance_sum.
            c_weight = Fraction(1)
            r_weight = Fraction(0)
            distance_sum = Fraction(0)
            for step, divisor in enumerate(divisors, 1):
                if divisor == 1:
                    r_weight += 1
                    distance_sum += STRIDE - step
                else:
                    c_weight /= divisor
                    r_weight /= divisor
                    distance_sum /= divisor
            if not r_weight or (STRIDE * r_weight).denominator != 1:
                continue
            c = r_weight.numerator
            r = (distance_sum - c_weight * c) / r_weight
            if r.denominator == 1 and 4 <= r <= STRIDE - 2:
                yield phase, divisors, r, c


if __name__ == "__main__":
    for candidate in reset_free_candidates():
        print("reset-free", *candidate)
    for candidate in reset_candidates():
        print("reset", *candidate)
