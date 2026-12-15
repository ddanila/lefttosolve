"""Check an interval proof for four distinct prime factors using exact rationals."""

from bisect import bisect_right
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path

from three_boxes import geometric, shifted


def sieve(limit):
    possible = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if possible[p]:
            for n in range(p * p, limit + 1, p):
                possible[n] = 0
    return [i for i in range(2, limit + 1) if possible[i]]


def verify(tree):
    primes = sieve(2_000_000)
    stream = iter(tree)
    leaves = 0
    margin = Fraction(1)

    def visit(low, high, powers, fixed):
        nonlocal leaves, margin
        if any(lo < 0 or (hi is not None and hi < lo) for lo, hi in zip(low, high)):
            raise ValueError("invalid interval")
        symbol = next(stream)
        if symbol == ".":
            bases = tuple(primes[i] for i in low)
            ends = tuple(primes[i] if i is not None else p for i, p in zip(high, bases))
            corner = tuple(a if i is not None else 0 for i, a in zip(high, powers))
            lower = shifted(ends, corner)
            upper = (
                shifted(bases, powers)
                + prod(
                    geometric(p, a if j in fixed else None)
                    for j, (p, a) in enumerate(zip(bases, powers))
                )
                - prod(map(geometric, bases, powers))
            )
            z = int(lower)
            if not z < lower <= upper < z + 1:
                raise ValueError((bases, ends, powers, fixed, lower, upper))
            margin = min(margin, lower - z, z + 1 - upper)
            leaves += 1
            return
        if symbol not in "01234567":
            raise ValueError(symbol)
        axis = int(symbol) % 4
        if symbol < "4":
            if axis in fixed:
                raise ValueError("fixed exponent")
            visit(low, high, powers, fixed | {axis})
            larger = list(powers)
            larger[axis] += 1
            visit(low, high, tuple(larger), fixed)
            return
        left = low[axis]
        right = high[axis]
        p = primes[left]
        pivot = p if p < 20 else (2 * p if right is None else (p + primes[right]) // 2)
        cut = bisect_right(primes, pivot)
        if not (left < cut < len(primes) and (right is None or cut <= right)):
            raise ValueError("invalid prime split")
        smaller = list(high)
        larger = list(low)
        for i in range(axis + 1):
            bound = cut - 1 - (axis - i)
            if smaller[i] is None or smaller[i] > bound:
                smaller[i] = bound
        for i in range(axis, 4):
            larger[i] = max(larger[i], cut + i - axis)
        visit(low, tuple(smaller), powers, fixed)
        visit(tuple(larger), high, powers, fixed)

    visit(tuple(range(4)), (None,) * 4, (1,) * 4, set())
    if next(stream, None) is not None:
        raise ValueError("unused instructions")
    print(f"Verified {leaves} leaves. Minimum margin ≈ {float(margin):.9g}")


if __name__ == "__main__":
    verify("".join(Path(__file__).with_name("four.tree").read_text().split()))
