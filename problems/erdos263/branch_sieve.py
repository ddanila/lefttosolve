"""Track the norm sign of one global first root admitting a second root."""
from functools import lru_cache
from itertools import product
from math import lcm

from cubic_monic import possible
from cubic_sieve import certificate
from valuation_cover import mul, power, sqrt_field, order

BOTH = frozenset((-1, 1))
PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31)


def factors(u, v, p):
    roots = [x for x in range(p) if not (x**3+u*x+v) % p]
    for x in roots:
        yield (-x % p,)
    if len(roots) == 1:
        x = roots[0]
        yield ((x*x+u) % p, x)
    if not roots:
        yield (v, u, 0)


def norms(u, f, p):
    # Evaluate f_cubic(x+j)-f_cubic(x) at the factor generator x.
    def shift(j):
        a, b, c = 3*j, 3*j*j, j**3+u*j
        if len(f) == 1:
            return ((a*f[0]**2-b*f[0]+c) % p,)
        if len(f) == 2:
            return ((c-a*f[0]) % p, (b-a*f[1]) % p)
        return c % p, b % p, a % p
    y = shift(-1)
    t = sqrt_field(tuple(-z % p for z in mul(y, shift(1), f, p)), f, p)
    if t is None:
        return set()
    n = power(t, (p**len(f)-1)//(p-1), f, p)
    assert not any(n[1:])
    out = set()
    for s in BOTH:
        h = tuple((a+4*s*b) % p for a, b in
                  zip(mul(y, y, f, p), mul(shift(-2), t, f, p)))
        if sqrt_field(h, f, p) is not None:
            out.add(n[0]*s**len(f) % p)
    return out


@lru_cache(None)
def signs(u, v, p):
    r = ((1+u)**2*(1+4*u)+27*v*v) % p
    if not r or not (4*u**3+27*v*v) % p:
        return BOTH
    values = {1}
    for f in factors(u, v, p):
        values = {x*y % p for x in values for y in norms(u, f, p)}
        if not values:
            break
    assert values <= {r, -r % p}
    return frozenset(s for s in BOTH if s*r % p in values)


@lru_cache(None)
def projection(p):
    out = {r: set() for r in range(1, p)}
    for u, v in product(range(p), repeat=2):
        r = ((1+u)**2*(1+4*u)+27*v*v) % p
        if not r or out[r] == BOTH:
            continue
        row = (1, 0, u, v)
        if certificate(row, [p], 12) or not possible(row, p):
            continue
        out[r].update(signs(u, v, p))
    return out


def chart(a, base, prime, start):
    places = [p for p in PRIMES if a*base*prime % p]
    period = lcm(4, *(order(prime, p) for p in places))
    result = []
    for k in range(start, start+period, 4):
        options = [projection(p)[base*pow(prime,k,p)*pow(a,-4,p) % p] for p in places]
        result.append((all(options), BOTH.intersection(*options)))
    return period, sum(x for x, _ in result), sum(bool(s) for _, s in result)


def common(row):
    a, b, c, d = row
    keep = BOTH
    for p in PRIMES:
        if a % p:
            u = (3*a*c-b*b)*pow(3*a*a,-1,p) % p
            v = (27*a*a*d-9*a*b*c+2*b**3)*pow(27*a**3,-1,p) % p
            s = signs(u, v, p)
            if not s:
                return None
            keep = keep & s
    return keep


def campaign():
    from nonmonic import targets
    from valuation_cover import windows, survivor
    from math import prod
    counts = [0]*5
    for a in targets():
        for base, free in windows(a):
            if not free:
                continue
            counts[0] += 1
            periods, rows = survivor(a, base, free)
            if not rows:
                continue
            counts[1] += 1
            places = [p for p in PRIMES if a*base % p and
                      any(s != BOTH for s in projection(p).values())]
            steps = [lcm(m, *(order(b, p) for p in places))
                     for m, b in zip(periods, free)]
            live = False
            for row in rows:
                for js in product(*(range(j,n,m) for j,n,m in zip(row,steps,periods))):
                    counts[2] += 1
                    keep = BOTH
                    for p in places:
                        r = base*pow(a,-4,p)*prod(pow(b,j,p) for b,j in zip(free,js))
                        keep = keep & projection(p)[r % p]
                    counts[3] += bool(keep)
                    live |= bool(keep)
            counts[4] += live
    return tuple(counts)


if __name__ == '__main__':
    import sys
    import json
    from collections import Counter
    for p in PRIMES:
        print(p, {r: sorted(s) for r, s in projection(p).items() if s != BOTH})
    print(chart(4, 27, 2, 14), chart(121, -27, 11, 12))
    print(campaign())
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as rows:
            print(Counter((level, str(sorted(s)) if s is not None else 'local')
                          for line in rows if line.startswith('[[')
                          for row, level in [json.loads(line)] if level
                          for s in [common(row)]))
