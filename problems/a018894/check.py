"""Independently replay NOELOO6's A018894 counterexample for R2.H2.R1.H2.

The full interval below the record is handled by the record bounds in
Research/A018894/README.md (commit e3fe907d9ea000f0f5bfd3acb51435fd53fc0beb).
For each prime we compute the best strict predecessor of the quotient
and check that the deleted prime occurs in it. All comparisons are exact.

Run with Python 3.11+ and assertions enabled. Use --table to print the
partition of the 7,580 primes by the record obstructing their deletion.
"""

import argparse
import hashlib
import math
import sys
from fractions import Fraction


def primes_to(n):
    ps = []

    def prime(m):
        for p in ps:
            if p*p > m:
                break
            if m % p == 0:
                return False
        return True

    for m in range(2, n+1):
        if prime(m):
            ps.append(m)
    return ps


def exponent(p):
    for bound, e in [(2, 17), (3, 10), (5, 7), (7, 6), (19, 4), (47, 3),
                     (277, 2), (77153, 1)]:
        if p <= bound:
            return e
    return 0


def score(p, e):
    """sigma(p^e)/phi(p^e), including the missing-prime case."""
    if e == 0:
        return Fraction(1)
    return Fraction(sum(p**j for j in range(e+1)), (p-1)*p**(e-1))


def prefixes(ps, cut, missing):
    """At each exact support retain only improving ratios in size order."""
    rows = [(1, Fraction(1), None)]
    best_short = rows[0][1]
    for p in ps[:cut]:
        d = 0
        power = 1
        while power <= missing:
            d += 1
            power *= p
        factors = [(p**e, score(p, e), e) for e in range(1, 2*d)]
        candidates = sorted((n*k, y*f, e) for n, y, limit in rows
                            for k, f, e in factors[:limit])
        best_short = max(best_short, rows[-1][1])
        rows = []
        for n, y, e in candidates:
            if not rows or rows[-1][1] < y:
                rows.append((n, y, e))
    return rows, best_short


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    ps = primes_to(78000)
    support = sum(exponent(p) > 0 for p in ps)
    assert support == 7580 and ps[support-1] == 77153
    primorial = math.prod(ps[:support])
    N = math.prod(p**exponent(p) for p in ps)
    sys.set_int_max_str_digits(40000)
    digest = hashlib.sha256(str(N).encode()).hexdigest()
    assert len(str(N)) == 33491
    assert digest == "ac00036f15444744e8fbe4e46e5365c41f78e6cccf9315b5d8a0cf9cd554e9db"
    print("Record", len(str(N)), "digits", digest)
    total = primorial
    cap = support
    while total*ps[cap] <= N:
        total *= ps[cap]
        cap += 1
    Q = ps[cap]
    cut = next(i+1 for i, p in enumerate(ps) if p*p >= Q)
    assert Q == 77479 and cut == 60 and ps[cut-1] == 281
    print("Last support", cap, "first missing prime", Q, "cut", cut)
    rows, best_short = prefixes(ps, cut, Q)
    assert len(rows) == 3032
    P0 = math.prod(ps[:cut])
    R0 = math.prod(score(p, 1) for p in ps[:cut])
    X = Fraction(N, primorial)
    assert X.denominator == 1
    Y = math.prod(score(p, exponent(p))/score(p, 1) for p in ps[:cut])
    assert N == math.prod(p**exponent(p) for p in ps[:cut])*math.prod(ps[cut:support])
    # Normalize size and score by those of the support-7580 primorial.
    # This turns every needed tail comparison into a small exact fraction.
    factors = {support: (Fraction(1), Fraction(1))}

    def factor(k):
        assert cut <= k <= cap
        if k not in factors:
            if k < support:
                z, y = factor(k+1)
                factors[k] = (z/ps[k], y/score(ps[k], 1))
            else:
                z, y = factor(k-1)
                factors[k] = (z*ps[k-1], y*score(ps[k-1], 1))
        return factors[k]

    low = X/ps[support-1]
    pool = []
    for n, y, _ in rows:
        extra, remainder = divmod(n, P0)
        assert not remainder and n < N//ps[support-1]
        k = support
        while k < cap and extra*factor(k+1)[0] < X:
            k += 1
        while extra*factor(k)[0] >= X:
            k -= 1
        while True:
            z, f = factor(k)
            v = extra*z
            assert v < X
            pool.append((v, y*f/R0, k, extra))
            # All shorter tails have smaller scores, and this one already
            # fits below every deletion threshold.
            if v < low:
                break
            k -= 1
    pool.sort()
    assert all(l[0] < r[0] for l, r in zip(pool, pool[1:]))
    # Match the immediate predecessor reported by the published verifier.
    previous = max(pool, key=lambda row: row[1])
    assert previous[2] == 7581
    assert previous[3] == int(
        "23208252486432305687128073071202094371870497073416064057347992268615"
        "7547756252645445994259142633110322757570179034252559307454915381732352000000"
    )
    assert previous[1] < Y
    assert best_short < Y*R0
    print("Prefixes", len(rows), "candidate extensions", len(pool))
    # For each threshold keep the *first* maximizer strictly below it.
    best = None
    pos = 0
    intervals = []
    for i in reversed(range(support)):
        p = ps[i]
        limit = X/p
        while pos < len(pool) and pool[pos][0] < limit:
            candidate = pool[pos]
            if best is None or candidate[1] > best[1]:
                best = candidate
            pos += 1
        assert best is not None
        size, value, k, extra = best
        # The normalization factor for actual ratios is at least R0.
        assert value*R0 > best_short
        assert size < limit and k > i
        e = exponent(p)
        deleted = Y*score(p, e-1)/score(p, e)
        assert deleted < value
        if not intervals or intervals[-1][2:] != [k, extra]:
            intervals.append([p, p, k, extra])
        else:
            intervals[-1][0] = p
    assert len(intervals) == len({(k, a) for _, _, k, a in intervals}) == 36
    print("Verified", support, "strict obstructions using", len(intervals), "records")
    if args.table:
        print("first_prime\tlast_prime\tsupport\textra")
        for interval in reversed(intervals):
            print(*interval, sep="\t")


if __name__ == "__main__":
    main()
