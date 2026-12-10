"""Enumerate even unitary perfect numbers with bounded prime support."""

import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import count
from math import isqrt, prod


@lru_cache(maxsize=200_000)
def prime_power_base(value: int) -> int | None:
    for divisor in range(2, isqrt(value) + 1):
        if value % divisor == 0:
            while value % divisor == 0:
                value //= divisor
            return divisor if value == 1 else None
    return value


def enumerate_numbers(max_factors: int):
    def search(powers: tuple[int, ...], bases: frozenset[int],
               partial: Fraction, remaining: int):
        if partial == 2:
            if 2 in bases:
                yield powers
            return
        if remaining == 0 or partial > 2:
            return

        minimum = powers[-1] + 1 if powers else 2
        if remaining == 1:
            # There is at most one final power solving partial * (1 + 1/x) = 2.
            x = partial / (2 - partial)
            if x.denominator == 1 and x >= minimum:
                value = int(x)
                base = prime_power_base(value)
                if base is not None and base not in bases and (2 in bases or base == 2):
                    yield powers + (value,)
            return

        for value in count(minimum):
            factor = Fraction(value + 1, value)
            # All remaining ratios are at most this ratio and greater than one.
            if partial * factor ** remaining < 2:
                break
            base = prime_power_base(value)
            if base is not None and base not in bases:
                yield from search(powers + (value,), bases | {base}, partial * factor,
                                  remaining - 1)

    yield from search((), frozenset(), Fraction(1), max_factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_factors", type=int, help="includes the prime 2")
    args = parser.parse_args()
    for powers in sorted(enumerate_numbers(args.max_factors), key=prod):
        print(prod(powers), powers)
