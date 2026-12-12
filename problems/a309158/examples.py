"""Small numerical checks for A309158. Run from the repository root with
scripts/capped.sh python3 problems/a309158/examples.py
"""

from math import isqrt


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % k for k in range(2, isqrt(n) + 1))]


def cutoffs(primes):
    # At each new upper prime, bit d of differences records a pair ending
    # here at distance d. Record all distances first attained at the cutoff.
    for i in range(1, 1000):
        p = primes[i]
        required = (2**(p + 1) - 1) // 3 - 1
        missing = required
        differences = 1
        previous = p
        for q in primes[i + 1:]:
            differences = (differences << (q - previous)) | 1
            previous = q
            if not missing & ~differences:
                yield i + 1, p, q, missing
                break
            missing &= ~differences
        else:
            raise ValueError(f"Insufficient primes for {p}")


def main():
    primes = primes_through(25000)
    prime = set(primes)
    equality, quintets = [], []
    plateaus = explained = 0
    prev_p = prev_cut = 0
    for n, p, m, last in cutoffs(primes):
        assert m <= 3 * p
        if p >= 7:
            assert p + primes[n] <= m + 5
        if m == 2 * p - 1:
            equality.append(p)
        if p >= 11 and {p+4, p+6, 2*p-3, 2*p-1} <= prime:
            quintets.append(p)
        if m == prev_cut:
            plateaus += 1
            # H3 with b = m-1. Every distance first attained at m must
            # be old and unable to use prev_p as its left endpoint.
            while last:
                bit = last & -last
                d = bit.bit_length() - 1
                if d > prev_p - 1 or prev_p + d in prime:
                    break
                last -= bit
            else:
                explained += 1
        prev_p, prev_cut = p, m
    print("Equality:", equality)
    print("Quintets:", quintets)
    print("Plateaus:", plateaus, "satisfying H3:", explained)
    assert equality == [3, 7, 37, 97]
    assert quintets == [37, 97, 1297, 2137]
    assert (plateaus, explained) == (625, 538)


if __name__ == "__main__":
    main()
