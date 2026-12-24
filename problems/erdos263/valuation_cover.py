"""Periodic necessary conditions for translated cubic resultants."""
from functools import lru_cache
from itertools import product
from math import gcd, lcm

from cubic_monic import possible
from cubic_sieve import certificate, invariant, primes, tables


def mul(x, y, f, p):
    """Multiply in the quotient by X^d + sum f_i X^i."""
    d = len(f)
    t = [0]*(2*d-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            t[i+j] += a*b
    for i in reversed(range(d, len(t))):
        for j, b in enumerate(f):
            t[i-d+j] -= t[i]*b
    return tuple(a % p for a in t[:d])


def power(x, n, f, p):
    r = (1,)+(0,)*(len(f)-1)
    while n:
        if n & 1:
            r = mul(r, x, f, p)
        n //= 2
        if n:
            x = mul(x, x, f, p)
    return r


def sqrt_field(x, f, p):
    """Tonelli-Shanks in an odd finite field. f must be irreducible."""
    if not any(x):
        return x
    one = (1,)+(0,)*(len(f)-1)
    n = p**len(f)-1
    if power(x, n//2, f, p) != one:
        return None
    s = 0
    while n % 2 == 0:
        s += 1
        n //= 2
    r = power(x, (n+1)//2, f, p)
    if s > 1:
        if len(f) == 3:
            z = (next(i for i in range(2, p) if not tables(p)[i]), 0, 0)
        else:
            z = next(z for z in product(range(p), repeat=len(f))
                     if any(z) and power(z, (p**len(f)-1)//2, f, p) != one)
        c = power(z, n, f, p)
        t = power(x, n, f, p)
        while t != one:
            i, v = 0, t
            while v != one:
                i += 1
                assert i < s
                v = mul(v, v, f, p)
            b = power(c, 2**(s-i-1), f, p)
            r = mul(r, b, f, p)
            c = mul(b, b, f, p)
            t = mul(t, c, f, p)
            s = i
    assert mul(r, r, f, p) == x
    return r


def extension(u, v, p, roots):
    # Linear factors are checked by actual backward histories. In the
    # separable case the remaining factor is either irreducible or absent.
    if len(roots) >= 2 or (4*u**3+27*v*v) % p == 0:
        return True
    if roots:
        a = roots[0]
        f = ((a*a+u) % p, a)
    else:
        f = (v, u, 0)
    def shift(j):
        c, b, a = j**3+u*j, 3*j*j, 3*j
        if len(f) == 2:
            return ((c-a*f[0]) % p, (b-a*f[1]) % p)
        return c % p, b % p, a % p
    y = shift(-1)
    S = tuple(-x % p for x in mul(y, shift(1), f, p))
    t = sqrt_field(S, f, p)
    if t is None:
        return False
    one = (1,)+(0,)*(len(f)-1)
    for sign in (-4, 4):
        h = tuple((x+sign*z) % p for x, z in
                  zip(mul(y, y, f, p), mul(shift(-2), t, f, p)))
        if not any(h) or power(h, (p**len(f)-1)//2, f, p) == one:
            return True
    return False


@lru_cache(None)
def projection(p, rootless=False):
    """One local witness per allowed normalized resultant. Zero is omitted."""
    assert p >= 5
    found = {}
    sq = tables(p)
    for u in range(p):
        roots = [[] for _ in range(p)]
        for t in range(p):
            roots[(-t**3-u*t) % p].append(t)
        traces = set()
        for t in range(p):
            x = (4*(2*t+6*u+3)) % p
            y = (t*t-9*u*u-12*u-3)**2 % p
            if x:
                traces.add(y*pow(x, -1, p) % p)
            elif not y:
                traces = set(range(p))
                break
        for r in sorted(traces - found.keys() - {0}):
            for v in sq[(r-(u+1)**2*(4*u+1))*pow(27, -1, p) % p]:
                row = (1, 0, u, v)
                if roots[v] and (rootless or certificate(row, [p], 12) or not possible(row, p)):
                    continue
                if extension(u, v, p, roots[v]):
                    found[r] = (u, v)
                    break
        if len(found) == p-1:
            break
    return found


def minimum(row):
    """Weights of the eleven distinct terms in descending A degree."""
    a, b, c, d, two, three = row
    return (4*a, a*3+c+two+three, 2*a+2*c+2*three, 2*a+2*d+3*three,
            2*a+2*b+two, a+c+2*b+two+three, a+d+c+b+two+2*three,
            a+3*c+2*two, 4*b, 3*b+d+2*two, 2*b+2*c)


def ties(p, e):
    """Partition valuations at cutoff+1, the last coordinate value means >=."""
    cap = 2*e+4
    for b in range(1, cap+1):
        for c, d in product(range(cap+1), repeat=2):
            if min(c, d):
                continue
            weights = minimum((e, b, c, d, int(p == 2), int(p == 3)))
            low = min(weights)
            if low >= cap or weights.count(low) > 1:
                yield b, c, d, tuple(i for i, t in enumerate(weights) if t == low)


def two_test():
    # If u,v are odd, X^3+uX+v is irreducible mod 2. A square root
    # in the cubic field therefore has odd common denominator.
    for u, v in product((1, 3), repeat=2):
        f = (v, u, 0)
        s = tuple(i % 4 for i in ((u+1)**2, -9*v, -3*(u+1)))
        assert all(mul(z, z, f, 4) != s for z in product(range(4), repeat=3))
    # In the surviving even case test the square in the Eisenstein order.
    allowed = set()
    for u, v in product(range(0, 8, 2), (2, 6)):
        f = (v, u, 0)
        s = tuple(i % 8 for i in ((u+1)**2, -9*v, -3*(u+1)))
        if any(mul(z, z, f, 8) == s for z in product(range(8), repeat=3)):
            allowed.add((u, v))
    assert allowed == set(product((0, 4), (2, 6)))


def tracks(a):
    """Disjoint finite and infinite ranges for each prime in the support."""
    from nonmonic import factors
    f = factors(a)
    for p in sorted(set(f) | {2, 3}):
        e = f.get(p, 0)
        if e > 1:
            yield p, tuple(range(4*e+4)) + (None,)
        elif p == 2:
            yield p, (2,) if e else (0,)
        elif p == 3:
            yield p, (0, 1, 3, 4, 5) if e else (0, 3)
        else:
            yield p, (0, 1, 2)


def windows(a):
    from nonmonic import factors
    ps, choices = zip(*tracks(a))
    for js in product(*choices):
        if not any(j is None or j > 2*factors(a).get(p, 0)+3
                   for p, j in zip(ps, js)):
            continue
        fixed = 1
        free = []
        for p, j in zip(ps, js):
            if j is None:
                free.append(p)
            else:
                fixed *= p**j
        for sign in (-1, 1):
            yield sign*fixed, tuple(free)


def order(b, m):
    assert gcd(b, m) == 1
    x = b % m
    n = 1
    while x != 1:
        x = x*b % m
        n += 1
    return n


def depths(e):
    """Negative root valuations truncated at zero, with the closer pair first."""
    assert e >= 2 and e % 3
    return {max(a, e-2*a) for a in range(1, e//2+1)}


def binary_units(e):
    # l=2^j L is odd. The fourth power of every odd unit is 1 mod 16.
    return {u for u in range(1, 16, 2) for j in depths(e)
            for l in range(1, 16, 2) if (u*(l-2**(j+1))-l) % 16 == 0}


def survivor(a, base, free):
    """Use only the auxiliary primes which actually remove a residue."""
    from nonmonic import factors
    exps = factors(a)
    # A distant pair is forced when the leading valuation is not a multiple of 3.
    forced = {p for p in free if exps[p] % 3}
    periods = []
    for p in free:
        m = 4 if p in forced else 1
        if a % 2:
            m = lcm(m, order(p, 8))
        if a % 5:
            m = lcm(m, order(p, 5))
        for q in forced:
            if q != p:
                m = lcm(m, order(p, 16 if q == 2 else q))
        periods.append(m)
    out = []
    for js in product(*(range(n) for n in periods)):
        powers = [p**j for p, j in zip(free, js)]
        r = base
        for x in powers:
            r *= x
        if a % 2 and r % 8 != 5:
            continue
        if a % 5 and r % 5 == 4:
            continue
        for p, j, x in zip(free, js, powers):
            if p not in forced:
                continue
            unit = -r//x
            if p == 2:
                if j % 4 != 2 or unit % 16 not in binary_units(exps[p]):
                    break
            elif j % 4 or pow(64*unit, (p-1)//gcd(4, p-1), p) != 1:
                break
        else:
            out.append(js)
    return periods, out


def auxiliary():
    """Only primes with a missing class need to enter the period LCM."""
    small = primes(251)[1:]
    # Probe higher primes with relatively smooth multiplicative groups.
    for p in small+[257, 337, 673, 1009, 1153, 1993]:
        assert p in primes(p)
        allowed = projection(p, True)
        if len(allowed) != p-1:
            allowed = projection(p)
        missing = set(range(1, p))-allowed.keys()
        assert missing == ({4} if p == 5 else set()), (p, missing)
        yield p, len(allowed)


def campaign(log=None):
    import json
    from nonmonic import targets, profiles, factors
    ps = primes(251)
    excluded = []
    for a in targets():
        if all(e == 1 for e in factors(a).values()):
            continue
        bounded = checked = live = total = 0
        for base, free in windows(a):
            periods, rows = survivor(a, base, free)
            if free:
                total += 1
                live += bool(rows)
                if log:
                    print(json.dumps([a, base, free, periods, rows]), file=log)
            elif rows:
                bounded += 1
                for row in profiles(a, base, True):
                    w = certificate(row, ps, 12)
                    assert w, row
                    checked += 1
                    if log:
                        print(json.dumps([a, base, row, w]), file=log)
        if not live:
            excluded.append(a)
        print(a, bounded, checked, live, total, flush=True)
    assert excluded == [9, 16, 25, 48, 49, 63, 75, 81, 99, 169, 243, 289, 361]
    print('excluded', excluded)


if __name__ == '__main__':
    import sys
    two_test()
    print("projections", list(auxiliary()), flush=True)
    with open(sys.argv[1], 'x') as out:
        campaign(out)
