"""Exact inverse denominators, finite residue graphs and coprime excursion controls."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod

from fixed import replay
from frequency import PRIMES, growing, switches


def inverse(u, x, g, w):
    """Recover (v,b) from two reduced numerators, the cancellation and final v."""
    if min(u, x, g, w) <= 0 or gcd(x, w) != 1:
        return None
    d = (g*x)**2 + 4*g*u*w
    r = isqrt(d)
    if r*r != d or (r+g*x) % (2*u):
        return None
    b = (r+g*x)//(2*u)
    v = b*u-g*x
    if v <= 0 or gcd(u, v) != 1 or b*v != g*w:
        return None
    return v, b


def audit(u, v, depth):
    """The seed denominator belongs to L. The initial partial numerator is -u."""
    L, S = v, -u
    rows = []
    stats = Counter()
    seen, arrived = set(), set()
    for _ in range(depth):
        b = 1+(2*v+u)//(2*u)
        f, g = gcd(b, L), gcd(b*u-v, b*v)
        x, w = (b*u-v)//g, b*v//g
        M, H = L//v, b//f
        U, A = M*u, L//f
        L, S = L*H, H*S+A
        N, V = L//w, (L//w)*x
        assert S == -V and gcd(U, f*V) == M and gcd(U, V) == gcd(M, N)
        assert gcd(S, L) == N and M*g == N*f and gcd(x, w) == 1
        for p in PRIMES:
            if A*f % p:
                continue
            if U % p and not V % p:
                assert A % p and H % p
                stats['entries'] += 1
                stats['reentries'] += p in seen
                arrived.add(p)
            if not U % p and V % p:
                seen.add(p)
                stats['exits'] += 1
                stats['completed'] += p in arrived
                arrived.discard(p)
            if A % p and H % p:
                stats['matches'] += 1
                if p == 2:
                    assert U % 2 != V % 2
        rows.append((u, x, g, v, b))
        u, v = x, w
    stats['steps'] = len(rows)
    for u, x, g, before, b in reversed(rows):
        assert inverse(u, x, g, v) == (before, b)
        v = before
    return stats


def census(limit=256):
    stats = Counter()
    for v in range(1, limit+1):
        for u in range(1, v+1):
            if gcd(u, v) != 1:
                continue
            for n in range(5):
                depth = replay(u, v, n)[1][0]
                if depth:
                    a = audit(u, v, depth)
                    stats.update(a)
                    stats.update(windows=1, multiple=int(a['completed'] >= 2))
    return stats


def solve(a, b, m):
    """All solutions of a*x = b modulo m, including singular branches."""
    d = gcd(a, m)
    if b % d:
        return ()
    k = m//d
    return range((b//d)*pow(a//d, -1, k) % k, m, k)


@lru_cache(maxsize=8192)
def edges(m, R, u, x, g, f, M, N, v):
    """Local graph for prescribed heights and squarefree tracked support R.

    R divides m. M,N are the portions of R in the multipliers before and after.
    Rows are (input residue, next denominator residue).
    """
    if gcd(u, v, m) != 1 or gcd(v, R) != R//M:
        return ()
    return tuple((b, w) for b in solve(u, v+g*x, m)
                 if gcd(b, R) == f and gcd(b*b, m) % gcd(g, m) == 0
                 for w in solve(g, b*v, m)
                 if gcd(x, w, m) == 1 and gcd(w, R) == R//N
                 and gcd(g*x, b*v, m) == gcd(g, m))


def propagate(path, m, R):
    """First failed edge (one-based) or zero. Carry all possible v along the path."""
    if m < 2 or m % R:
        raise ValueError('tracked support must divide the modulus')
    states = set(range(m))
    for i, (u, x, g, f, M, N) in enumerate(path, 1):
        states = {w for v in states
                  for _, w in edges(m, R, u % m, x % m, g, gcd(f, R),
                                    gcd(M, R), gcd(N, R), v)}
        if not states:
            return i
    return 0


@lru_cache(maxsize=65536)
def next_prime(n):
    while any(n % d == 0 for d in range(2, isqrt(n)+1)):
        n += 1
    return n


def stages(start, stop, primes=None):
    """A model enforcing the adjacent gcd identities, without a denominator."""
    if start < 100 or stop <= start:
        raise ValueError('require 100 <= start < stop')
    for s in range(start, stop):
        active = growing(s) if primes is None else primes
        R = prod(active)
        M, N = gcd(s, R), gcd(s+1, R)
        E, X = prod(switches(s, s+1, active)), prod(switches(s+1, s, active))
        f, g = E*X, E*E
        u, end = s//M, (s+1)//N
        goal = g*end
        if u <= R or f < 2:
            raise ValueError('increase starting scale or include 2')
        while True:
            x = next_prime(u+isqrt(u))
            if x >= goal:
                break
            yield u, x, 1, 1, M, M
            u = x
        assert gcd(u, goal) == 1
        yield u, end, g, f, M, N


def signed(P, x, padding=0):
    """Signed controls. Each clean quadruple fixes the reduced state."""
    u = 1+P*x
    for s in (1, -1):
        yield (s*u, s*x, P*P, P, 1, P), s*P, P, s
        for _ in range(padding):
            for t in (s, -s):
                yield (t*x, t*(x-1), 1, 1, P, P), t, 1, t
                yield (t*(x-1), -t*x, 1, 1, P, P), t, -1, -t
        yield (s*x, -s*u, 1, P, P, 1), s, -P, -s*P


if __name__ == '__main__':
    print('fixed', dict(census()))
    path = list(stages(1600, 1610, (2, 3, 5)))
    print('coprime steps', len(path))
    for R in (2, 3, 5, 7, 11, 30):
        control = [row for row, *_ in signed(R, 17, 1)]
        print('support', R, 'signed failures', [propagate(control, R**k, R) for k in (1, 2)],
              'first coprime failure', [propagate(path, R**k, R) for k in (1, 2)]
              if 30 % R == 0 else 'outside support')
