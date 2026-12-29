"""Reproduce smooth-divisor obstructions and the large desk example.

All computations use integers. Run without -O so the checks cannot disappear.
"""
from math import isqrt, prod

DESK = 36763505712561258066823058578725056830309414975323267170959727
PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31)


def poly(k):
    return k * (9 * k - 7) // 2


def last(n):
    k = (isqrt(72 * (n - 1) + 49) + 7) // 18
    assert poly(k) < n <= poly(k + 1)
    return k


def lift(n, k, m, p):
    """Lift one solution of fixed parity from m to p*m."""
    roots = [r for r in range(k, 2 * p * m, 2 * m)
             if (n - poly(r)) % (p * m) == 0]
    assert len(roots) == 1
    return roots[0]


def smooth_hits(n, outer, inner):
    """All (index, modulus, quotient) with even modulus and passing bound."""
    limit = last(n)
    hits = set()
    for parity in (0, 1):
        y, t = parity, 1
        while y <= limit and t <= n:
            k, m = y, t
            while k <= limit and m <= n:
                if m % 2 == 0:
                    two = m & -m
                    three = m // two
                    sigma = (2 * two - 1) * ((3 * three - 1) // 2)
                    j = k + (limit - k) // (2 * m) * (2 * m)
                    while j >= k and n - poly(j) <= m * (sigma + 1):
                        q, rem = divmod(n - poly(j), m)
                        assert rem == 0 and 1 <= q <= sigma + 1
                        hits.add((j, m, q))
                        j -= 2 * m
                k = lift(n, k, m, inner)
                m *= inner
            y = lift(n, y, t, outer)
            t *= outer
    return hits


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def chain(n, k, factors):
    assert poly(k) + prod(factors) == n
    prefix = 1
    for p in factors:
        assert prime(p) and p <= prefix + 1
        prefix *= p


def check(n, p, t, expected, k, factors, *, include_odd=True):
    disc = 72 * n + 49
    assert 2592000000 < n and disc == t * p**2 and prime(t)
    if p != 1:
        assert prime(p) and p >= 151 and 3097 <= t < 360 * p**2 and t % 24 == 1
    for l in PRIMES:
        residues = {j * j % l for j in range(l)}
        assert t % l not in residues and disc % l not in residues
    assert not smooth_hits(n, 2, 3) and not smooth_hits(n, 3, 2)
    gaps = []
    for j in range(last(n) + 1):
        r = n - poly(j)
        assert r > 1
        q = r
        for l in (2, 3):
            while q % l == 0:
                q //= l
        d = r // q
        if include_odd or r % 2 == 0:
            assert r > 3 * d**2
        if r % 2 == 0:
            gaps.append((r - 3 * d**2, j, d, r))
    assert (len(gaps), min(gaps)) == expected
    chain(n, k, factors)
    print(n, last(n) + 1, len(gaps), min(gaps), k, prod(factors))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for p in PRIMES:
        assert prime(p)
    check(2611107404, 1, 187999733137, (12045, (99712, 24088, 128, 148864)),
          899, [2, 3, 3, 3, 43, 173, 6491])
    check(2832060929, 163, 7674673, (12544, (265256, 25086, 8, 265448)),
          25034, [2, 3, 3, 3, 3, 101, 733], include_odd=False)
    check(104464029829, 601, 20823337, (76182, (757290, 152362, 6, 757398)),
          18058, [2] + [3] * 7 + [2447, 9623])
    hits = smooth_hits(DESK, 3, 2)
    assert hits == smooth_hits(DESK, 2, 3)
    indices = {j for j, _, _ in hits}
    assert len(hits) == 73 and len(indices) == 28
    assert max(m // (m & -m) for _, m, _ in hits) == 3**49
    assert (858899493906757048569260154410, 2**25 * 3**49,
            4165090869547252477222111288627) in hits
    print("Desk example", len(hits), "passing triples,", len(indices), "indices")


if __name__ == "__main__":
    main()
