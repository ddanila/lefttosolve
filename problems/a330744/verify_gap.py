"""Reproduce the two finite computations behind the A330744 counterexample."""

from functools import cache
from math import isqrt, prod

BOUND = 1_927_522_396_800
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def divisor_count(shape):
    return prod(exponent + 1 for exponent in shape)


def canonical_values(bound, level=0, value=1, shape=(), cap=None):
    """Enumerate consecutive-prime products with nonincreasing exponents."""
    yield value, shape
    cap = bound.bit_length() - 1 if cap is None else cap
    if level == len(PRIMES):
        assert value * 43 > bound
        return
    prime = PRIMES[level]
    for exponent in range(1, cap + 1):
        next_value = value * prime**exponent
        if next_value > bound:
            break
        yield from canonical_values(
            bound, level + 1, next_value, shape + (exponent,), exponent
        )


def left_records(bound):
    candidates = sorted(canonical_values(bound))
    records = []
    record_count, last_value = 0, 1
    for value, shape in candidates:
        count = divisor_count(shape)
        if count > record_count:
            record_count = count
            if value % last_value == 0:
                last_value = value
                records.append((value, shape))
    return len(candidates), records


@cache
def factors(n):
    return sorted(
        {factor for d in range(1, isqrt(n) + 1) if n % d == 0 for factor in (d, n // d)}
    )


def next_minimum(value, signature):
    """Minimize a fixed divisor count by factoring it into exponent-plus-one factors."""
    best = 2 * value
    best_shape = (signature[0] + 1,) + signature[1:] if signature else (1,)
    target = divisor_count(best_shape)

    def visit(remaining, cap, level, value, shape):
        nonlocal best, best_shape
        if remaining == 1:
            if value < best:
                best, best_shape = value, shape
            return
        if level == len(PRIMES):
            assert value * 43 >= best
            return
        for factor in factors(remaining):
            if factor == 1:
                continue
            if factor > cap or factor > best.bit_length():
                break
            candidate = value * PRIMES[level] ** (factor - 1)
            if candidate < best:
                visit(remaining // factor, factor, level + 1, candidate, shape + (factor - 1,))

    visit(target, target, 0, 1, ())
    return best, best_shape


def main():
    candidates, left = left_records(BOUND)
    assert (candidates, len(left)) == (4857, 20)
    value, shape = left[-1]
    assert (value, shape, divisor_count(shape)) == (BOUND, (7, 4, 2, 1, 1, 1, 1, 1, 1), 7680)
    print(f"Left record {len(left)}: {value}, {shape}, {divisor_count(shape)} divisors")

    value, shape = 1, ()
    for index in range(1, 48):
        value, shape = next_minimum(value, shape)
        if index in (46, 47):
            count = divisor_count(shape)
            assert count == {46: 6912, 47: 8064}[index]
            print(f"Right index {index}: {value}, {shape}, {count} divisors")


if __name__ == "__main__":
    main()
