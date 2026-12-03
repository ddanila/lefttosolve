"""Reproduce the screened A328040 digit table on standard output."""

from collections import defaultdict
from itertools import accumulate
from math import isqrt
from pathlib import Path
from textwrap import wrap

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
MAX_ROTATION = 2_462_689


def main():
    gap_file = Path(__file__).with_name("screened-prime-half-gaps.txt")
    half_gaps = "".join(gap_file.read_text().split())
    primes = [2, *accumulate((2 * ALPHABET.index(c) for c in half_gaps), initial=3)]

    sieve = bytearray(b"\x01") * (MAX_ROTATION + 1)
    sieve[:2] = b"\x00\x00"
    for divisor in range(2, isqrt(MAX_ROTATION) + 1):
        if sieve[divisor]:
            square = divisor * divisor
            sieve[square::divisor] = b"\x00" * ((MAX_ROTATION - square) // divisor + 1)
    assert len(primes) == 10_000 and primes == [
        n for n in range(primes[-1] + 1) if sieve[n]
    ]

    by_rotation = defaultdict(list)
    for prime in primes[2:]:
        for digit in range(2, min(len(ALPHABET) - 1, (prime - 1) // 2) + 1):
            rotation = digit * (prime - digit) + 1
            if rotation <= MAX_ROTATION and sieve[rotation]:
                by_rotation[rotation].append((prime, digit))

    prefix = set(primes)
    ordered_rotations = sorted(
        by_rotation, key=lambda r: (r not in prefix, -len(by_rotation[r]), r)
    )
    digits = {}
    for rotation in ordered_rotations:
        for prime, digit in by_rotation[rotation]:
            digits.setdefault(prime, digit)

    encoded = "".join(ALPHABET[digits[prime]] for prime in primes[2:])
    print("\n".join(wrap(encoded, 100)))


if __name__ == "__main__":
    main()
