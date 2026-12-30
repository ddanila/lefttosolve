"""Independent finite checks for OEIS A275494 and Reda's gap example."""

from math import isqrt


def can_sum(parts, target):
    """Bit j is set if a subset of the parts seen so far sums to j."""
    bits, mask = 1, (1 << (target + 1)) - 1
    for d in parts:
        if d <= target:
            bits |= (bits << d) & mask
            if (bits >> target) & 1:
                return True
    return False


def initial_terms(exponent):
    limit = 1 << exponent
    parts = [[] for _ in range(limit)]
    for d in range(1, limit // 2):
        for m in range(2 * d, limit, d):
            parts[m].append(d)
    blocked = bytearray(limit)
    hits, counts = [], [0] * exponent
    for n in range(1, limit):
        if blocked[n]:
            continue
        excess = sum(parts[n]) - n
        if excess <= 0 or can_sum(parts[n], min(n, excess)):
            continue
        hits.append(n)
        counts[n.bit_length() - 1] += 1
        # A nonprimitive weird divisor itself contains a primitive one.
        for m in range(2 * n, limit, n):
            blocked[m] = 1
    return hits, counts


def divisors(n):
    ds = set()
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            ds.update((i, n // i))
    return sorted(ds)


def gap_example():
    k, p, q, c = 8, 977, 1069, 1
    s, n = 2 ** (k + 1) - 1, (2**k) * p * q
    assert s + 1 < p < q and all(len(divisors(r)) == 2 for r in (p, q))
    proper = divisors(n)[:-1]
    excess = sum(proper) - n
    assert n == 267369728 and len(proper) == 35
    assert excess == s * (p + q + 1) - p * q == 1604
    assert c * q + s < excess < (c + 1) * p
    # A subset summing to n would have a complementary subset of this sum.
    assert not can_sum(proper, excess)
    # Stronger than required here, all proper divisors are deficient.
    assert all(sum(divisors(d)) < 2 * d for d in proper)
    print(f"{n} has {len(proper)} deficient proper divisors and unattainable excess {excess}")


if __name__ == "__main__":
    # https://oeis.org/A275494/b275494.txt, indices 0 through 16
    expected = [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 2, 1, 1, 4]
    hits, counts = initial_terms(len(expected))
    assert counts == expected, counts
    assert hits[:8] == [70, 836, 4030, 5830, 7192, 7912, 9272, 10792]
    print(f"Checked 1 to {2**len(expected)-1} inclusive, {len(hits)} hits", hits)
    gap_example()
