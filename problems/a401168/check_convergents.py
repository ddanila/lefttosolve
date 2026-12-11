"""Exact bounded check of the A401168 continued-fraction exclusion strip."""

import argparse
from math import isqrt


def alpha_interval(bits: int) -> tuple[int, int, int]:
    """Enclose atanh(1/sqrt(3)) with a common power-of-two denominator."""
    scale = 1 << bits
    root = isqrt(scale * scale // 3)

    # atanh(1/sqrt(3)) = (1/sqrt(3)) * sum(3**-j / (2*j+1)).
    term_scale = scale
    index = 0
    sum_lower = 0
    while term_scale:
        # Successive Euclidean divisions by 3 preserve floor(scale / 3**j).
        sum_lower += term_scale // (2 * index + 1)
        term_scale //= 3
        index += 1
    # Each included term loses less than one grid unit. Since 3**index
    # exceeds scale, the omitted scaled tail is less than one grid unit.
    sum_upper = sum_lower + index + 1
    return root * sum_lower, (root + 1) * sum_upper, scale * scale


def check(count: int, bits: int) -> tuple[int, int, int]:
    lower, upper, scale = alpha_interval(bits)
    lo_num, lo_den = lower, scale
    hi_num, hi_den = upper, scale
    p_prev, p = 0, 1
    q_prev, q = 1, 0
    below_odd = 0
    max_multiplier = 0

    for index in range(count):
        digit, lo_rem = divmod(lo_num, lo_den)
        hi_digit, hi_rem = divmod(hi_num, hi_den)
        if digit != hi_digit:
            raise ValueError(f"precision exhausted at convergent {index}")
        p_prev, p = p, digit * p + p_prev
        q_prev, q = q, digit * q + q_prev

        if index % 2 == 0:
            gap_numerator = lower * q - p * scale
            if gap_numerator <= 0:
                raise ValueError(f"could not certify lower convergent {index}")
            if q % 2:
                below_odd += 1
                # If S=q*k is an odd square, violating the quarter strip
                # requires 4*q*gap_numerator*k^2 < scale.
                cutoff = isqrt((scale - 1) // (4 * q * gap_numerator))
                max_multiplier = max(max_multiplier, cutoff)
                for multiplier in range(1, cutoff + 1, 2):
                    square = q * multiplier
                    if isqrt(square) ** 2 == square:
                        raise ValueError(
                            f"strip not excluded at index {index}, multiplier {multiplier}"
                        )
        elif upper * q >= p * scale:
            raise ValueError(f"could not certify upper convergent {index}")

        if index + 1 < count:
            if not (lo_rem and hi_rem):
                raise ValueError(f"interval endpoint terminates at convergent {index}")
            lo_num, lo_den, hi_num, hi_den = hi_den, hi_rem, lo_den, lo_rem

    return below_odd, max_multiplier, q.bit_length()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=20000)
    parser.add_argument("--bits", type=int, default=80000)
    args = parser.parse_args()
    if args.count < 1 or args.bits < 2:
        parser.error("count must be positive and bits must be at least two")
    odd, multiplier, denominator_bits = check(args.count, args.bits)
    print(f"excluded quarter-strip crossings for indices 0 through {args.count - 1}")
    print(f"below-alpha convergents with odd denominator: {odd}")
    print(f"largest multiplier cutoff: {multiplier}")
    print(f"last denominator bit length: {denominator_bits}")
