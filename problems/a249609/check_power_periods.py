"""Filter exponent residue classes for odd-popcount binomials at power-of-two rows."""

import argparse
from math import factorial, lcm


def prime_divisors(value: int):
    candidate = 2
    while candidate * candidate <= value:
        if value % candidate == 0:
            yield candidate
            while value % candidate == 0:
                value //= candidate
        candidate += 1
    if value > 1:
        yield value


def parity_period(denominator: int) -> int:
    if denominator == 1:
        return 2
    order = denominator
    for prime in prime_divisors(denominator):
        order = order // prime * (prime - 1)
    for prime in prime_divisors(order):
        while order % prime == 0 and pow(2, order // prime, denominator) == 1:
            order //= prime
    assert pow(2, order, denominator) == 1
    return 2 * order


def numerator_coefficients(index: int) -> list[int]:
    coefficients = [1]
    for root in range(index):
        constant = coefficients + [0]
        shifted = [0] + coefficients
        coefficients = [b - root * a for a, b in zip(constant, shifted, strict=True)]
    return coefficients


def parity(exponent: int, coefficients: list[int], denominator: int) -> int:
    base = 1 << exponent
    carry = 0
    blocks = []
    for coefficient in coefficients:
        carry, digit = divmod(coefficient + carry, base)
        blocks.append(digit)
    assert carry == 0

    result = remainder = 0
    for digit in reversed(blocks):
        block, remainder = divmod((remainder << exponent) + digit, denominator)
        result ^= block.bit_count() & 1
    assert remainder == 0
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-index", type=int, choices=range(2, 20), default=8)
    args = parser.parse_args()
    modulus = 1
    survivors = [0]
    for index in range(2, args.max_index + 1):
        denominator = factorial(index)
        denominator //= denominator & -denominator
        period = parity_period(denominator)
        coefficients = numerator_coefficients(index)
        # Replacing 2^e by a larger base preserves the coefficient borrows.
        # Every representative must also have 2^e >= index.
        threshold = max(index, max(map(abs, coefficients)) + 2).bit_length()
        new_modulus = lcm(modulus, period)
        cache = {}
        next_survivors = []
        for residue in survivors:
            for candidate in range(residue, new_modulus, modulus):
                exponent = threshold + (candidate - threshold) % period
                if exponent not in cache:
                    cache[exponent] = parity(exponent, coefficients, denominator)
                if cache[exponent]:
                    next_survivors.append(candidate)
        modulus, survivors = new_modulus, next_survivors
        print(index, threshold, period, modulus, len(survivors), sorted(survivors)[:12], flush=True)
        if not survivors:
            break


if __name__ == "__main__":
    main()
