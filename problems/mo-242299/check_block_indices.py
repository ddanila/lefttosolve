"""Check block valuations and finite prime budgets for the alternating cases."""
from math import comb, factorial, isqrt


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


def check_mixed_orbit_prime_budget():
    bell = [1]
    for size in range(24):
        bell.append(sum(comb(size, j) * bell[j] for j in range(size + 1)))

    for large_orbits in range(3, 15):
        if bell[large_orbits + 9] > 2 ** (11 * (large_orbits - 1) + 1):
            raise SystemExit(f"Insufficient prime budget for {large_orbits} large orbits")

    for complement in range(2, 256):
        least_term = max(74, complement + 1)
        exponent = complement - complement.bit_count()
        if least_term ** exponent <= factorial(complement):
            raise SystemExit(f"Insufficient prime budget for complement {complement}")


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
    check_mixed_orbit_prime_budget()
    print("Verified the finite mixed-orbit prime budgets.")
