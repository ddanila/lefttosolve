"""Exact crossing counts, shared cancellation costs and polynomial walks."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod

from prime_history import barrier, replay, window


def crossings(heights, mods):
    """Return period, actual upward crossings, ceiling bound and old bound."""
    if not heights or not mods:
        raise ValueError('need nonempty heights and moduli')
    t, R = barrier(heights[0], mods)
    K = len(mods)
    if any((u-t) % R < K for u in heights):
        raise ValueError('height in a forbidden interval')
    count = skips = excess = 0
    for x, y in zip(heights, heights[1:]):
        actual = max(0, (y-t)//R-(x-t)//R)
        e = max(0, y-x-K)
        paid = (e+R-1)//R
        assert actual <= paid <= e
        count += actual
        skips += paid
        excess += e
    assert heights[-1] < t+R*count <= t+R*skips < heights[0]+R*(1+skips)
    return R, count, skips, excess


def sharing(rows, spans):
    """Both endpoints count for encounters. Only steps count for depth."""
    depth = [0]*(len(rows)-1)
    hits = losses = 1
    for m, n in spans:
        if not 0 <= m <= n < len(rows):
            raise ValueError('invalid span')
        hit = gcd(rows[m].v, prod(s.u for s in rows[m:n+1]))
        lost = rows[m].v//gcd(*(s.v for s in rows[m:n+1]))
        assert lost % hit == 0
        hits *= hit
        losses *= lost
        for i in range(m, n):
            depth[i] += 1
    exact = prod((b.cancellation//a.cancellation)**w
                 for a, b, w in zip(rows, rows[1:], depth))
    W = max(depth, default=0)
    assert exact % losses**2 == 0
    assert rows[-1].cancellation**W % exact == 0
    return hits, losses, W


def families(rows):
    N = len(rows)-1
    all_pairs = [(m, n) for m in range(N) for n in range(m+1, N+1)]
    yield 'all', all_pairs
    yield 'steps', [(m, m+1) for m in range(N)]
    for name, length in [('linear', lambda m: m), ('square', lambda m: m*m),
                         ('exponential', lambda m: 2**m)]:
        yield name, [(m, m+length(m)) for m in range(1, N) if m+length(m) <= N]
    # Recovery ends at the first return to the previous height following a drop.
    recovery = []
    for m in range(N):
        if rows[m+1].u < rows[m].u:
            for n in range(m+2, N+1):
                if rows[n].u >= rows[m].u:
                    recovery.append((m, n))
                    break
    yield 'recovery', recovery


def audit_cost(inputs, rows):
    stats = Counter(windows=1)
    for name, spans in families(rows):
        hits, losses, depth = sharing(rows, spans)
        stats[name+'_spans'] += len(spans)
        stats[name+'_overlap'] += int(depth > 1)
        stats[name+'_hit'] += int(hits > 1)
        stats[name+'_lost'] += int(losses > 1)
    for m in range(len(inputs)):
        entering = sorted(c for c in window(inputs, rows, m, m).cores if c > 1)
        for n in range(m+1, len(rows)):
            w = window(inputs, rows, m, n)
            heights = [s.u for s in rows[m:n+1]]
            hit = gcd(rows[m].v, prod(heights))
            stats['reentry'] += int(gcd(rows[m].v, rows[n].v) > w.common)
            stats['intervals'] += 1
            if any(not path(heights, p) for p in (2, 3, 5, 7, 11)):
                assert rows[n].cancellation >= 2*rows[m].cancellation
                stats['blocked'] += 1
                stats['blocked_without_hit'] += int(hit == 1)
            for K in range(1, len(entering)+1):
                R = prod(entering[:K])
                steps = sum((max(0, y-x-K)+R-1)//R for x, y in zip(heights, heights[1:]))
                if heights[-1] >= heights[0]+R*(1+steps):
                    assert gcd(hit, R) > 1
                    stats['forced_loss'] += 1
            mods = sorted(c for c in w.cores if c > 1)
            for K in range(1, len(mods)+1):
                R, count, paid, old = crossings(heights, mods[:K])
                stats['certificates'] += 1
                stats['improved'] += int(paid < old)
                stats['multiple'] += int(count >= 2)
                stats['exact'] += int(count == paid)
                stats['crossings'] += count
                # A larger modulus can round more favorably. Compare all
                # subsets on short traces while keeping the main count stable.
                if len(mods) <= 8:
                    best = min(r*(1+s) for r, _, s, _ in
                               (crossings(heights, ds) for ds in combinations(mods, K)))
                    stats['optimized'] += int(best < R*(1+paid))
    return stats


def primes(limit):
    return [p for p in range(2, limit+1) if all(p % j for j in range(2, isqrt(p)+1))]


def path(values, p):
    """Possible denominator residues after the last step. Endpoints included."""
    states = set(range(p))
    for x, y in zip(values, values[1:]):
        if x % p:
            inv = pow(x, -1, p)
            states = {z*(z+y)*inv % p for z in states}
        elif y % p and -y % p in states:
            states = set(range(p))
        else:
            return set()
    return states


def walk(word, p):
    """At a zero of u, v is pinned to minus the next numerator."""
    if len(word) != p or word[0] % p or p < 2:
        raise ValueError('expected one prime period starting with a zero')
    start = -word[1] % p
    if not start:
        return False
    states = {start}
    for x, y in zip(word, word[1:]+word[:1]):
        if x % p:
            inv = pow(x, -1, p)
            states = {z*(z+y)*inv % p for z in states} - {0}
        else:
            if -y % p not in states:
                return False
            states = set(range(1, p))
        if not states:
            return False
    return start in states


def first_failure(f, ps):
    for p in ps:
        values = [f(i) % p for i in range(p)]
        if 0 in values:
            i = values.index(0)
            if not walk(values[i:]+values[:i], p):
                return p
    return None


def quadratics(bound=100, limit=97):
    ps = primes(limit)
    # Translate a monic quadratic by an integer to make its linear term 0 or 1.
    return {(a, c): first_failure(lambda n: n*n+a*n+c, ps)
            for a in range(2) for c in range(-bound, bound+1)}


if __name__ == '__main__':
    print(dict(replay(inspect=audit_cost)))
    result = quadratics()
    print('quadratic failures', dict(Counter(result.values())))
    print('survivors', [k for k, p in result.items() if p is None])
