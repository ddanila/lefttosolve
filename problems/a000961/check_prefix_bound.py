"""Reproduce the finite A000961 completion bound using integer arithmetic."""

from math import isqrt


SCALE = 10**30
BOUND = 437_445


def prime_flags(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for prime in range(2, isqrt(limit) + 1):
        if flags[prime]:
            start = prime * prime
            flags[start::prime] = bytes((limit - start) // prime + 1)
    return flags


def excluded_primes(flags, limit, contains_three):
    """Match disjoint pairs (p, q) with p dividing q minus one."""
    used = set()
    excluded = set()
    for small in range(5, 5000, 2):
        if not flags[small] or small in used or (contains_three and small % 3 != 2):
            continue
        for large in range(2 * small + 1, limit + 1, 2 * small):
            if flags[large] and large not in used and (not contains_three or large % 3 == 2):
                used.update((small, large))
                excluded.add(large)
                break
    return excluded


def check_prefixes(flags, limit, contains_three, length):
    excluded = excluded_primes(flags, limit, contains_three)
    reciprocal_sum, product, count = 0, SCALE, 0
    for prime in range(3, limit + 1, 2):
        allowed = (prime == 3 or prime % 3 == 2) if contains_three else prime != 3
        if not allowed or not flags[prime] or prime in excluded:
            continue
        count += 1
        reciprocal_sum += (SCALE + prime - 1) // prime
        product = (product * (prime - 1) + prime - 1) // prime
        upper = reciprocal_sum + product
        if count == length:
            return len(excluded), prime, upper
        assert upper < 2 * SCALE, (contains_three, count, prime)
        # With 3, parity excludes e < 2. Without 3, the odd lengths
        # also need the upper bound for the candidate completion.
        if not contains_three and count % 2:
            assert (prime + 1) * (2 * SCALE - upper) > SCALE, (count, prime)
    raise AssertionError("sieve ends before the specified prefix length")


if __name__ == "__main__":
    flags = prime_flags(20_000_000)
    without = check_prefixes(flags, 10_000_000, False, BOUND)
    assert without[:2] == (536, 6_393_529) and without[2] >= 2 * SCALE
    with_three = check_prefixes(flags, 20_000_000, True, BOUND - 1)
    assert with_three == (264, 13_425_539, 1540057718445047844805760855778)
    print(f"Both branches exclude every preceding-set size below {BOUND:,}.")
