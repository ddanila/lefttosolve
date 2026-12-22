"""Exact finite diagnostics for reduced prefix scales and denominator windows."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod

from fixed import replay

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def trap(P, D, b, q):
    """Return the candidate total numerator for the specified q, or None."""
    if min(D, b, q) <= 0 or P < 0:
        raise ValueError('require positive D,b,q and nonnegative P')
    if b > q*D:
        return None
    a, r = divmod(q*P+q*D//b+1, D)
    return None if r else a


def small_passes(P, D, b):
    """Enumerate reduced passing fractions with 2q < D by continued fractions."""
    if min(D, b) <= 0 or P < 0:
        raise ValueError('invalid prefix')
    n, d = P*b+D, D*b
    r, a, s, q = 0, 1, 1, 0
    while d:
        k, rem = divmod(n, d)
        n, d = d, rem
        r, a, s, q = a, k*a+r, q, k*q+s
        if 2*q >= D:
            break
        if trap(P, D, b, q) == a:
            yield a, q


def scales(q, D):
    """Possible h before using the numerator and reducedness."""
    d = gcd(q, D)
    # The census keeps q small. Retain the divisors of d.
    return tuple(d*j for j in range(1, d+1) if d % j == 0)


def pull_interval(lo, hi, u, x, g):
    """Preimage of the closed interval for w under v(v+gx)=guw.

    Rounding is outward to include exactly the positive integer v
    satisfying the two inequalities. Integrality of w is tested separately.
    """
    if not 0 < lo <= hi or min(u, x, g) <= 0:
        raise ValueError('invalid interval or reduced data')

    def last(rhs):
        return (isqrt((g*x)**2+4*rhs)-g*x)//2

    return last(g*u*lo-1)+1, last(g*u*hi)


def exact_path(y, steps, bounds):
    """One denominator must propagate through all prescribed reduced data."""
    if len(bounds) != len(steps)+1:
        raise ValueError('one band per observation required')
    for (u, x, g), (lo, hi) in zip(steps, bounds):
        if not lo <= y <= hi or gcd(u, y) != 1:
            return False
        b, r = divmod(y+g*x, u)
        if r:
            return False
        y, r = divmod(b*y, g)
        if r or gcd(x, y) != 1:
            return False
    return bounds[-1] is None or bounds[-1][0] <= y <= bounds[-1][1]


@lru_cache(maxsize=16384)
def fiber(p, a, c, w):
    return tuple(v for v in range(p) if (v*(v+a)-c*w) % p == 0)


def pull_roots(p, step, roots):
    u, x, g = step
    return {v for w in roots for v in fiber(p, g*x % p, g*u % p, w)}


def sieve(path, primes=PRIMES):
    """At each start intersect all later zero constraints for each prime.

    The endpoint anchor needs the outgoing step. The modulus may vary
    with the start. Only necessary quadratic congruences are imposed.
    """
    result = [{} for _ in path]
    for p in primes:
        roots = None
        for i in reversed(range(len(path))):
            u, x, g = path[i]
            if roots is not None:
                roots = pull_roots(p, path[i], roots)
            if u % p == 0:
                anchor = {-g*x % p}
                roots = anchor if roots is None else roots & anchor
            if roots is not None:
                result[i][p] = roots
    return result


def audit(a, q, n, depth, observe=None):
    """Treat the fixed rational seed a/q as the total of this restarted window."""
    if min(a, q, depth) <= 0 or gcd(a, q) != 1 or n < 0:
        raise ValueError('positive reduced seed, nonnegative offset and positive depth required')
    P, D, u, v = 0, 1, a, q
    states, steps, bounds = [], [], []
    stats = Counter(windows=1, steps=depth)
    for i in range(n, n+depth):
        A = 1 << (1 << i)
        lo, hi = max(1, u*A//2-u+1), (3*u*A-1)//2
        assert lo <= v <= hi
        bounds.append((lo, hi))
        b = 1+(2*v+u)//(2*u)
        h, r = divmod(q*D, v)
        z = a*D-q*P
        assert not r and z == h*u and h == gcd(z, q*D) and h in scales(q, D)
        g = gcd(b*u-v, b*v)
        x, w = (b*u-v)//g, b*v//g
        k = gcd(b*P+D, b*D)
        assert k % gcd(b, D) == 0 and gcd(b, D)**2 % k == 0
        assert (b-1)*z-q*D == h*(g*x-u)
        assert h*(g*x-u) % gcd(b-1, D) == 0
        guess = trap(P, D, b, q)
        assert (guess == a) == (b <= q*D and h*g*x <= b)
        if 2*q < D and guess == a:
            assert (a, q) in small_passes(P, D, b)
        stats.update(trap_pass=int(guess is not None), correct=int(guess == a),
                     small_correct=int(2*q < D and guess == a),
                     nontrivial=int(h > 1), common=int(gcd(b-1, D) > 1))
        states.append((P, D, u, v))
        steps.append((u, x, g))
        P, D = (b*P+D)//k, b*D//k
        assert h*g*w == k*q*D
        u, v = x, w

    residues = sieve(steps)
    interval = bounds[-1]
    for i in reversed(range(depth)):
        P, D, u, v = states[i]
        if i+1 < depth:
            low, high = pull_interval(*interval, *steps[i])
            interval = max(low, bounds[i][0]), min(high, bounds[i][1])
        assert interval[0] <= v <= interval[1]
        roots = residues[i]
        assert all(v % p in S for p, S in roots.items())
        stats['anchors'] += len(roots)
        stats['singleton_products'] += bool(roots) and prod(map(len, roots.values())) == 1
        stats['multiple_primes'] += len(roots) >= 2
        choices = [q*D//h for h in scales(q, D)]
        reduced = [y for y in choices if gcd(u, y) == 1]
        real = [y for y in reduced if interval[0] <= y <= interval[1]]
        local = [y for y in reduced if all(y % p in S for p, S in roots.items())]
        joint = [y for y in real if y in local]
        exact = [y for y in joint if exact_path(y, steps[i:-1], bounds[i:])]
        # No band is known beyond the final accepted observation.
        full = [y for y in exact if exact_path(y, steps[i:], bounds[i:]+[None])]
        compatible = [y for y in full if (q*P+(q*D//y)*u) % D == 0]
        assert v in compatible
        if observe is not None:
            for y in compatible:
                observe(states, steps, q, i, y, y != v)
        for label, survivors in [('choices', choices), ('reduced', reduced), ('real', real),
                                 ('local', local), ('joint', joint), ('exact', exact),
                                 ('full', full), ('compatible', compatible)]:
            stats[label] += len(survivors)
        stats['ambiguous'] += len(full) > 1
        stats['long_ambiguous'] += len(full) > 1 and depth-i >= 3
    return stats


def census(limit=256, observe=None, *, indexed=False):
    """Replay each reduced seed. Indexed observers also receive its initial offset."""
    totals = Counter()
    for q in range(1, limit+1):
        for a in range(1, q+1):
            if gcd(a, q) == 1:
                for n in range(5):
                    depth = replay(a, q, n)[1][0]
                    if depth:
                        observer = (lambda *args, n=n: observe(*args, n)) if indexed and observe else observe
                        totals.update(audit(a, q, n, depth, observer))
    return totals


if __name__ == '__main__':
    print(dict(census()))
