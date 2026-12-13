"""Replay the published A362889 prefix and check the support and counting lemmas."""
from math import isqrt, prod
from pathlib import Path
import sys


def factors(t):
    out = set()
    for p in range(2, isqrt(t) + 1):
        if t % p == 0:
            out.add(p)
            while t % p == 0:
                t //= p
    if t > 1:
        out.add(t)
    return out


def replay(rows):
    assert rows[:2] == [(1, 1), (2, 2)]
    limit = len(rows)
    primes = [p for p in range(2, 2*limit + 10) if factors(p) == {p}]
    used = {1, 2}
    support = [set(), set(), {2}]
    bases = [set(), set(), {2}]
    mult = [1, 1, 1]
    cursor = {}
    for i, (n, term) in enumerate(rows[2:], 3):
        pair = support[-1] | support[-2]
        q = max(pair)
        base = set()
        for p in primes:
            if p > q:
                if not base:
                    base.add(p)
                break
            if p not in pair:
                base.add(p)
        assert q < primes[-1] and base and n == i
        b = prod(base)
        t = cursor.get(b, 1)
        while b*t in used:
            t += 1
        assert t <= n and b*t == term
        cursor[b] = t + 1
        used.add(term)
        mult.append(t)
        support.append(base | factors(t))
        bases.append(base)
        if n >= 4:
            assert base.isdisjoint(pair)
            if max(base) <= q:
                assert all(p <= mult[n-1] for p in base - support[n-3])
    return primes, used, support, bases, mult


def check(rows):
    primes, used, support, bases, mult = replay(rows)
    N = len(rows)
    T = max(mult)
    universe = set().union(*support)
    assert T <= N
    assert all(sum(p > T for p in s) <= 1 for s in support)
    assert sum(p > T for p in universe) <= 3
    P = sum(p <= T for p in primes) + 3
    assert len(universe) <= P
    for K in (2, 3, 5, 10, 30):
        D = K * 2**sum(p <= K for p in primes)
        large = [{p for p in s if p > K} for s in support]
        for r in range(3):
            indices = range(3 + r, N + 1, 3)
            exceptional = 0
            counts = {}
            for n in indices:
                if max(mult[n-1:n+1]) > K:
                    exceptional += 1
                    continue
                key = frozenset(large[n])
                counts[key] = counts.get(key, 0) + 1
                assert counts[key] <= D
                if n <= 5:
                    assert len(key) <= 1
                if len(key) >= 2:
                    assert key <= large[n-3]
            assert len(indices) <= exceptional + D * (1 + P*(1+exceptional))
        m = K + 1
        peaks = {}
        for n in range(3, N+1):
            if mult[n] >= m:
                b = prod(bases[n])
                peaks[b] = max(peaks.get(b, 0), mult[n])
        images = [b*m*j*j for b, t in peaks.items() for j in range(1, isqrt(t//m)+1)]
        assert set(images) <= used and len(images) == len(set(images))
        V = sum(x % m == 0 for x in used)
        E = sum(t >= m for t in mult)
        assert T < m*(V+1)
        assert E**2 <= 4*T*m*V**2
        print(f'm={m}, large multipliers={E}, square witnesses={len(images)}, multiples={V}')
    print(f'{N} terms checked, first missing {next(i for i in range(1, N+2) if i not in used)}')


if __name__ == '__main__':
    check([tuple(map(int, line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
           if line.strip() and not line.startswith('#')])
