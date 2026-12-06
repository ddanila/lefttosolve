"""Check the range below Granville and Ramaré's central-binomial bound."""
from math import isqrt


def factorial_valuation(n, prime):
    valuation = 0
    while n:
        n //= prime
        valuation += n
    return valuation


def squarefree_block_sizes(blocks, maximum):
    primes = [
        p for p in range(2, blocks * maximum + 1)
        if all(p % divisor for divisor in range(2, isqrt(p) + 1))
    ]
    return [
        size for size in range(2, maximum + 1)
        if all(
            factorial_valuation(blocks * size, p)
            - blocks * factorial_valuation(size, p)
            - factorial_valuation(blocks, p) < 2
            for p in primes if p <= blocks * size
        )
    ]


if __name__ == "__main__":
    expected = {2: [2, 3, 4, 6, 9, 10, 12, 36], 3: [2]}
    actual = {blocks: squarefree_block_sizes(blocks, 2081) for blocks in expected}
    if actual != expected:
        raise SystemExit(f"Unexpected squarefree block sizes: {actual}")
    print(actual)
