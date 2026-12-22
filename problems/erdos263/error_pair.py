"""Exact two-coordinate tests for reduced prefixes. No floating point."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

from normal import census, trap


def basis(d, a, c, k=1):
    """Basis for Z(a,c)+d Z² intersected with y divisible by k."""
    if min(d, k) <= 0:
        raise ValueError('positive modulus and cancellation required')
    g = gcd(a, d)
    period = (d//g)*gcd(g, c)
    w = c*pow(a//g, -1, d//g) % period
    h = gcd(period, k)
    step = h//gcd(w, h)
    lift = -(w*step//h)*pow(period//h, -1, k//h) % (k//h)
    return (g*step, w*step+period*lift), (0, lcm(period, k))


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def height(u):
    return max(abs(u[0]), abs(u[1]))


def shortest(d, a, c, k=1):
    """Return one shortest nonzero vector in the maximum norm, including axes."""
    u, v = basis(d, a, c, k)
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        s, t = dot(u, u), dot(u, v)
        if 2*abs(t) <= s:
            break
        m = (2*t+s)//(2*s)
        v = (v[0]-m*u[0], v[1]-m*u[1])
    # A contender has squared length <= 2s. The component perpendicular
    # to u costs >= 3s/4 per squared unit of v, hence |n| <= 1.
    # Up to sign n=1 or the contender is u. Then |m| <= sqrt(2)+1/2.
    candidates = [u]+[(v[0]+m*u[0], v[1]+m*u[1]) for m in (-1, 0, 1)]
    return min(candidates, key=height)


def hits(d, a, B):
    """Yield n mod d with a*n congruent to some x in [1,B]."""
    if d < 1 or B < 0:
        raise ValueError('positive modulus and nonnegative radius required')
    g = gcd(a, d)
    period = d//g
    inverse = pow(a//g, -1, period)
    for x in range(1, min(d, B)//g+1):
        yield from range(inverse*x % period, d, period)


def allowed(d, b, B):
    """Allowed residues of the following input minus one. Cost O(B²) outputs."""
    return {r for t in hits(d, b-1, B) for a in (b*t, -b*t) for r in hits(d, a, B)}


def edge(P, D, b, following, K=1):
    """Return (minimal error pair, cancellation, strict-box integer radius).

    None means the determinant test cannot certify a single direction.
    A zero pair means no admissible direction.
    """
    if min(D, b, following, K) <= 0 or gcd(P, D) != 1:
        raise ValueError('positive parameters and reduced prefix required')
    k = gcd(b*P+D, b*D)
    radius = (D-1)//(K*b)
    a, c = b-1, b*(following-1)
    u, v = basis(D, a, c, k)
    if 2*radius**2 >= u[0]*v[1]:
        return None
    x, y = shortest(D, a, c, k)
    if x*y == 0 or height((x, y)) > radius:
        x = y = 0
    return (x, y), k, radius


def chain(edges):
    """Smallest simultaneous integer multipliers up to sign, or () if impossible."""
    if not edges or any(e is None for e in edges):
        raise ValueError('need nonempty list of certified edges')
    ratios = [Fraction(1)]
    for i, ((x, y), k, _) in enumerate(edges):
        if not x*y:
            return ()
        if i:
            (_, prev), loss, _ = edges[i-1]
            ratios.append(ratios[-1]*Fraction(prev, loss*x))
    scale = lcm(*(r.denominator for r in ratios))
    values = tuple(int(scale*r) for r in ratios)
    if any(abs(t)*height(u) > radius for t, (u, _, radius) in zip(values, edges)):
        return ()
    return values


def recover_total(P, D, b, following, x, y):
    """Only possible rational total for this direction when the gap is nonzero."""
    gap = b*b-b+1-following
    if not gap:
        return None
    z = (b*b-gap)*x-y
    qD = (b-1)*z-gap*x
    if not qD:
        return None
    return Fraction(P, D)+Fraction(z, qD)


def observe(stats, states, steps, q, i, v, alternative):
    """Replay the actual path and every surviving alternative starting at i."""
    P, D, u, _ = states[i]
    a, rem = divmod(q*P+q*D//v*u, D)
    assert not rem
    rows = []
    for u, x, g in steps[i:]:
        b, rem = divmod(v+g*x, u)
        assert not rem
        k = gcd(b*P+D, b*D)
        z = a*D-q*P
        E = (b-1)*z-q*D
        rows.append((P, D, b, k, z, E))
        P, D, v = (b*P+D)//k, b*D//k, b*v//g
    prefix = 'alt_' if alternative else ''
    stats[prefix+'suffixes'] += 1
    if not alternative:
        rows = rows[:2]  # count each original edge once
    for (P, D, b, k, z, x), (N, M, c, _, w, e) in zip(rows, rows[1:]):
        y = k*e
        assert k*w == b*z-q*D
        assert b*b*x == (b*b-b+1-c)*k*w+y
        assert (y-b*(c-1)*z) % D == 0
        if b*b-b+1 != c:
            assert recover_total(P, D, b, c, x, y) == Fraction(a, q)
        passes = trap(P, D, b, q) == a and trap(N, M, c, q) == a
        stats[prefix+'pairs'] += 1
        stats[prefix+'both_correct'] += int(passes)
        stats[prefix+'nonzero'] += int(x*y != 0)
        radius = (D-1)//b
        if radius <= 256:
            choices = allowed(D, b, radius)
            assert len(choices) <= 2*radius**2
            assert not x*y or height((x, y)) > radius or (c-1) % D in choices
            stats[prefix+'sieved'] += 1
            if (c-1) % D in choices:
                stats[prefix+'allowed'] += 1
            elif gcd(b-1, D) <= radius:
                stats[prefix+'sieve_excludes'] += 1
        if gcd(b-1, D)*b >= D:
            continue
        stats[prefix+'gcd_survives'] += 1
        if height(shortest(D, b-1, b*(c-1)))*b >= D:
            stats[prefix+'pair_excludes'] += 1
        result = edge(P, D, b, c)
        if result is None:
            stats[prefix+'wide'] += 1
        elif not chain([result]):
            stats[prefix+'edge_excludes'] += 1
            assert not x*y or height((x, y))*b >= D
        else:
            stats[prefix+'edge_survives'] += 1
            if passes:
                stats[prefix+'both_survive'] += 1


def replay(limit=256):
    stats = Counter()
    census(limit, observe=lambda *args: observe(stats, *args))
    return stats


def overlap_scan():
    """Finite independent reduced starts and near-square perturbations."""
    stats = Counter()
    for b in range(5, 26):
        for D in range(b+1, b*b//2):
            for delta in range(-4, 5):
                c = b*b-b+1-delta
                k = gcd(b+D, b*D)
                N, M = (b+D)//k, b*D//k
                left = edge(1, D, b, c)
                if left is None or not chain([left]):
                    continue
                for shift in range(-4, 5):
                    right = edge(N, M, c, c*c-c+1-shift)
                    if right is None or not chain([right]):
                        continue
                    stats['local'] += 1
                    if not chain([left, right]):
                        stats['overlap_excludes'] += 1
                        stats.setdefault('example', (D, b, c, c*c-c+1-shift))
    return stats


if __name__ == '__main__':
    print(dict(replay()))
    print(dict(overlap_scan()))
