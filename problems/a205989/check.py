"""Cross-check ShortCover.lean by enumerating complete remainder orbits."""
from math import gcd, isqrt


def orbit(k):
    seen = set()
    r = 1 % k
    while r not in seen:
        seen.add(r)
        r = 10 * r % k
    return seen


def check(n):
    count = 10**n
    covers = set()
    for k in range(1, 4 * count):
        residues = orbit(k)
        covered = len({count * r // k for r in residues}) == count
        if covered:
            covers.add(k)
            if k % 2 == 0 and k // 2 not in covers:
                raise ValueError(f"Halving failed at {n=}, {k=}")
        if k >= 2 * count:
            continue
        p = next((d for d in range(2, isqrt(k) + 1) if k % d == 0), k)
        rest, m = k, 0
        while p > 1 and rest % p == 0:
            rest //= p
            m += 1
        predicted = (gcd(k, 10) == 1 and rest == 1 and m > 0
                     and 2 * count < k + p and len(residues) == k - k // p)
        if predicted != covered:
            raise ValueError(f"Criterion failed at {n=}, {k=}")
        if covered and m >= 2 and not (
                2 * count < (p + 1)**m and m < (2 * count).bit_length()):
            raise ValueError(f"Root bound failed at {n=}, {k=}")
    if covers and gcd(min(covers), 10) != 1:
        raise ValueError(f"Least denominator failed at {n=}")
    short = sum(k < 2 * count for k in covers)
    even = sum(k % 2 == 0 for k in covers)
    print(f"{n=}: {short} covers below 2N, {even} even covers below 4N")


if __name__ == "__main__":
    for length in (1, 2, 3):
        check(length)
