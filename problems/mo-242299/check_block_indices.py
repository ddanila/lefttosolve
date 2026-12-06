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


def check_mixed_symmetric_prime_budget():
    partitions = [[1]]
    for size in range(1, 15):
        previous = partitions[-1]
        partitions.append([0] + [
            previous[parts - 1] + parts * (previous[parts] if parts < size else 0)
            for parts in range(1, size + 1)
        ])

    primes = [p for p in range(2, 47)
              if all(p % divisor for divisor in range(2, isqrt(p) + 1))]
    for degree in range(9, 16):
        index = comb(degree + 31, 31)
        if all(index % (prime * prime) for prime in primes):
            if sum(index % prime == 0 for prime in primes) < 4:
                raise SystemExit(f"Insufficient prime budget for degree {degree} plus 31")

    for large_orbits in range(1, 15):
        for complement in range(1, 32):
            max_small_orbits = min(complement, 6, complement.bit_count() + 1)
            cancelled = 0
            while (9 * large_orbits + 1) ** (cancelled + 1) <= factorial(complement):
                cancelled += 1
            final_primes = max(complement - cancelled, 3 if complement >= 9 else 1)
            if large_orbits == 1 and complement == 31:
                final_primes = max(final_primes, 4)
            primes_bound = 3 * (large_orbits - 1) + final_primes

            for small_orbits in range(1, max_small_orbits + 1):
                scaled_weight = sum(
                    count * ((parts + 2) ** small_orbits + parts ** small_orbits)
                    for parts, count in enumerate(partitions[large_orbits])
                )
                limit = 2 ** (primes_bound + small_orbits)
                if complement >= 3:
                    if large_orbits == 1:
                        scaled_weight += 2 ** (small_orbits - 1 - max(small_orbits - 3, 0))
                    else:
                        scaled_weight *= 3
                        limit *= 2
                if limit < scaled_weight:
                    raise SystemExit(
                        f"Insufficient weighted budget for {large_orbits} large orbits "
                        f"and complement {complement} with {small_orbits} small orbits"
                    )


def small_orbit_partitions(total, maximum):
    if total == 0:
        yield ()
    for size in range(min(total, maximum), 0, -1):
        for rest in small_orbit_partitions(total - size, size):
            yield (size, *rest)


def check_remaining_symmetric_partitions():
    primes = [p for p in range(2, 32)
              if all(p % divisor for divisor in range(2, isqrt(p) + 1))]
    actual = []
    for degree in range(9, 32):
        for sizes in small_orbit_partitions(degree, 8):
            exponent = [
                factorial_valuation(degree, p)
                - sum(factorial_valuation(size, p) for size in sizes)
                for p in primes
            ]
            if any(value > 1 for value in exponent):
                continue
            available = tuple(p for p, value in zip(primes, exponent)
                              if value == 0 and p <= max(sizes))
            actual.append((sizes, available))
    expected = [
        ((6, 4), ()),
        ((8, 3), (2, 7)),
        ((7, 4), (7,)),
        ((6, 5), (5,)),
        ((6, 4, 1), ()),
        ((8, 6), (2, 5)),
    ]
    if actual != expected:
        raise SystemExit(f"Unexpected remaining symmetric orbit partitions: {actual}")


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
    check_mixed_symmetric_prime_budget()
    check_remaining_symmetric_partitions()
    print("Verified the finite mixed-orbit prime budgets and remaining orbit partitions.")
