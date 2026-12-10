"""Enumerate sums of at most five positive five-full integers."""

from math import isqrt

LIMIT = 20_000_000


def full_numbers(limit, exponent):
    primes = []
    prime = 2
    while prime**exponent <= limit:
        if all(prime % q for q in primes if q <= isqrt(prime)):
            primes.append(prime)
        prime += 1

    def generate(start, value):
        yield value
        for index in range(start, len(primes)):
            prime = primes[index]
            power = prime**exponent
            if value * power > limit:
                break
            while value * power <= limit:
                yield from generate(index + 1, value * power)
                power *= prime

    return sorted(generate(0, 1))


def covered_sums(numbers, maximum_terms, limit):
    mask = (1 << (limit + 1)) - 1
    covered = 1  # The empty sum.
    for _ in range(maximum_terms):
        previous = covered
        for value in numbers:
            covered |= previous << value
        covered &= mask
    return covered


def main():
    numbers = full_numbers(LIMIT, 5)
    covered = covered_sums(numbers, 5, LIMIT)
    missing = ((1 << (LIMIT + 1)) - 1) ^ covered
    count, largest = missing.bit_count(), missing.bit_length() - 1
    assert (len(numbers), count, largest) == (139, 319_580, 19_999_864)
    print(f"{count:,} missing sums through {LIMIT:,}; largest {largest:,}.")


if __name__ == "__main__":
    main()
