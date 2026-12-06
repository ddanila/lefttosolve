"""Check the range below Granville and Ramaré's central-binomial bound."""
from math import isqrt


def factorial_valuation(n, prime):
    valuation = 0
    while n:
        n //= prime
        valuation += n
    return valuation


def block_sizes_without_repeated_odd_primes(blocks, maximum, max_twos):
    primes = [
        p for p in range(2, blocks * maximum + 1)
        if all(p % divisor for divisor in range(2, isqrt(p) + 1))
    ]
    return [
        size for size in range(2, maximum + 1)
        if all(
            factorial_valuation(blocks * size, p)
            - blocks * factorial_valuation(size, p)
            - factorial_valuation(blocks, p) <= (max_twos if p == 2 else 1)
            for p in primes if p <= blocks * size
        )
    ]


if __name__ == "__main__":
    expected = {
        1: {2: [2, 3, 4, 6, 9, 10, 12, 36], 3: [2]},
        2: {2: [2, 3, 4, 6, 7, 9, 10, 11, 12, 21, 22, 28, 36, 37, 784], 3: [2]},
    }
    for max_twos, expected_sizes in expected.items():
        actual = {
            blocks: block_sizes_without_repeated_odd_primes(blocks, 2081, max_twos)
            for blocks in expected_sizes
        }
        if actual != expected_sizes:
            raise SystemExit(f"Unexpected block sizes for v2 <= {max_twos}: {actual}")
        print(max_twos, actual)
