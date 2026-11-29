"""Generate affine candidates for strides eight and ten."""

from fractions import Fraction
from itertools import product
from math import gcd


def patterns(stride, first_phase, length):
    options = []
    for phase in range(first_phase, first_phase + length):
        common = gcd(stride, phase)
        options.append([d for d in range(1, common + 1) if common % d == 0])
    return product(*options)


def reset_free_candidates(stride):
    for divisors in patterns(stride, 1, stride):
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
        slope = Fraction(stride * add_sum, multiplier - 1)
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


def reset_candidates(stride):
    for phase in range(stride):
        for divisors in patterns(stride, phase + 1, stride - 1):
            # Before the reset at n, model the input as an affine function of n.
            # The constant part is c_weight*c + r_weight*R - distance_sum.
            c_weight = Fraction(1)
            r_weight = Fraction(0)
            distance_sum = Fraction(0)
            for step, divisor in enumerate(divisors, 1):
                if divisor == 1:
                    r_weight += 1
                    distance_sum += stride - step
                else:
                    c_weight /= divisor
                    r_weight /= divisor
                    distance_sum /= divisor
            if not r_weight or (stride * r_weight).denominator != 1:
                continue
            c = r_weight.numerator
            r = (distance_sum - c_weight * c) / r_weight
            if r.denominator == 1 and 4 <= r <= stride - 2:
                yield phase, divisors, r, c


def branch_obstruction(stride, phase_offset, divisors, r, slope, offset):
    """Find a failure on an infinite congruence class, or return None."""
    for phase, divisor in enumerate(divisors, phase_offset + 1):
        if slope.denominator != 1 or offset.denominator != 1:
            return phase, "nonintegral affine coefficients"
        for cycle in range(1, 100):
            index = stride * cycle + phase
            value = int(slope * cycle + offset)
            observed = gcd(value, index)
            if observed != divisor:
                return phase, cycle, observed
        if divisor == 1:
            slope += stride
            offset += phase + r
        else:
            slope /= divisor
            offset /= divisor
    return None


DENOMINATORS_TEN = {
    (1, 1, 1, 1, 1, 2, 1, 2, 1, 1),
    (1, 1, 1, 2, 1, 2, 1, 1, 1, 1),
    (1, 2, 1, 2, 1, 1, 1, 1, 1, 1),
}
DETERMINANTS_TEN = {
    (1, 1, 1, 1, 1, 1, 1, 2, 1, 1): (1, 11),
    (1, 1, 1, 1, 1, 2, 1, 1, 1, 1): (9, 11),
    (1, 1, 1, 2, 1, 1, 1, 1, 1, 1): (7, 11),
    (1, 2, 1, 1, 1, 1, 1, 1, 1, 1): (5, 11),
}


def check_stride_ten():
    stride = 10
    for divisors, slope, r_or_scale, offset in reset_free_candidates(stride):
        if divisors[-1] != 1:
            reason = branch_obstruction(stride, 0, divisors, r_or_scale, slope, offset)
        elif divisors in DENOMINATORS_TEN:
            reason = "nonintegral intercept" if r_or_scale.denominator == 1 and offset.denominator != 1 else None
        else:
            phase, prime = DETERMINANTS_TEN[divisors]
            scale = r_or_scale
            # Propagate A*k + C*R + B to the designated addition phase.
            for j, divisor in enumerate(divisors[:phase - 1], 1):
                if divisor == 1:
                    slope, scale, offset = slope + stride, scale + 1, offset + j
                else:
                    slope, scale, offset = slope / divisor, scale / divisor, offset / divisor
            constant = slope * phase - stride * offset
            coefficient = -stride * scale
            if gcd(stride, prime) == 1 and slope > 0 and constant % prime == coefficient % prime == 0:
                reason = phase, "determinant divisible by", prime
            else:
                reason = None
        if reason is None:
            raise AssertionError(f"Unresolved reset-free pattern {divisors}")
        print("reset-free", divisors, reason)
    for phase, divisors, r, c in reset_candidates(stride):
        reason = branch_obstruction(stride, phase, divisors, r, Fraction(0), Fraction(c))
        if reason is None:
            raise AssertionError(f"Unresolved reset pattern {(phase, divisors, r, c)}")
        print("reset", phase, divisors, r, c, reason)


if __name__ == "__main__":
    for candidate in reset_free_candidates(8):
        print("stride eight reset-free", *candidate)
    for candidate in reset_candidates(8):
        print("stride eight reset", *candidate)
    check_stride_ten()
