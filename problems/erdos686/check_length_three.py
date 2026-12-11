"""Exact bounded scan for the centered cubic identity at ratios 4 and 25."""

import argparse
from fractions import Fraction
from math import isqrt


def floor_cube_root(value):
    """Return the integer cube root by bisection."""
    lower = 0
    upper = 1 << ((value.bit_length() + 2) // 3)
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle**3 <= value:
            lower = middle
        else:
            upper = middle
    return lower


class InsufficientPrecision(ValueError):
    """The rational bracket straddles a continued-fraction boundary."""


def candidates(ratio, limit):
    """Return convergents and intermediate convergents through the denominator limit."""
    scale = 10 * limit**2
    while True:
        try:
            return list(candidates_from_bracket(ratio, limit, scale))
        except InsufficientPrecision:
            scale *= 10


def candidates_from_bracket(ratio, limit, scale):
    root = floor_cube_root(ratio * scale**3)
    lower = Fraction(root, scale)
    upper = Fraction(root + 1, scale)
    previous_num, previous_den = 1, 0
    older_num, older_den = 0, 1
    while True:
        digit = lower.numerator // lower.denominator
        if digit != upper.numerator // upper.denominator:
            raise InsufficientPrecision("The rational interval no longer determines the next digit")
        if previous_den == 0:
            yield digit, 1
        else:
            last = min(digit, (limit - older_den) // previous_den)
            for multiple in range(1, last + 1):
                yield (older_num + multiple * previous_num,
                       older_den + multiple * previous_den)
        next_num = older_num + digit * previous_num
        next_den = older_den + digit * previous_den
        if next_den > limit:
            return
        older_num, previous_num = previous_num, next_num
        older_den, previous_den = previous_den, next_den
        if lower == digit or upper == digit:
            raise InsufficientPrecision("The rational interval reached an integer endpoint")
        lower, upper = 1 / (upper - digit), 1 / (lower - digit)


def scan(ratio, limit):
    """Recover the common scaling factor of each reduced candidate."""
    hits = set()
    tested = 0
    for numerator, denominator in candidates(ratio, limit):
        tested += 1
        cubic_difference = ratio * denominator**3 - numerator**3
        linear_difference = ratio * denominator - numerator
        if cubic_difference == 0 or linear_difference % cubic_difference:
            continue
        quotient = linear_difference // cubic_difference
        if quotient <= 0:
            continue
        factor = isqrt(quotient)
        smaller = denominator * factor
        larger = numerator * factor
        if factor**2 == quotient and 2 <= smaller <= limit and smaller + 3 <= larger:
            assert larger**3 - larger == ratio * (smaller**3 - smaller)
            hits.add((smaller, larger))
    return tested, sorted(hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**100)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("--limit must be at least 2")
    for ratio in (4, 25):
        tested, hits = scan(ratio, args.limit)
        print(f"ratio {ratio}, centered index ≤ {args.limit}: {tested} candidates, {hits}")


if __name__ == "__main__":
    main()
