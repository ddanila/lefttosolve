"""Finite periodic tests. All congruences and interval checks use integers."""
from math import gcd, isqrt, prod
from random import Random
from functools import lru_cache


def factors(x):
    p = 2
    while p*p <= x:
        while x % p == 0:
            yield p
            x //= p
        p += 1
    if x > 1:
        yield x


def phase(word):
    """Return d, a, t for H=a*t^(1/d), d minimal and t d-power-free (factored)."""
    d = (1 << len(word))-1
    exps = {}
    for j, x in enumerate(reversed(word)):
        for p in factors(x):
            exps[p] = exps.get(p, 0)+(1 << j)
    g = gcd(d, *exps.values())
    a = prod(p**(e//d) for p, e in exps.items())
    t = tuple(sorted((p, (e % d)//g) for p, e in exps.items() if e % d))
    return d//g, a, t


@lru_cache(maxsize=512)
def squares(p):
    return {x*x % p: x for x in range(1, (p+1)//2)}


@lru_cache(maxsize=200000)
def preimage(segment, p):
    # Work back from the last required zero. Reject multiple roots.
    x, _, w = segment[-3:]
    a = squares(p).get(-w*pow(x, -1, p) % p)
    if a is None:
        return None
    vals = {a, -a % p}
    for i in reversed(range(1, len(segment)-2)):
        x, v, w = segment[i-1:i+2]
        if x == p:
            vals = {(w*pow(v, -1, p)-t) % p for t in vals}
        else:
            inv = pow(2*x, -1, p)
            vals = {((v+c)*inv) % p for t in vals
                    if (a := squares(p).get((v*v+4*x*(t*v-w)) % p)) is not None
                    for c in (a, -a)}
        if not vals:
            return None
    return min(vals)


def roots(word, p):
    """Lift simple branches digit by digit. A miss does not prove exclusion."""
    r, m, prev = 0, 1, 0
    for j in range(1, len(word)-1):
        if word[j] != p:
            continue
        target = preimage(tuple(word[prev:j+2]), p)
        if target is None:
            return None

        def residue(a):
            b, mod = a, m*p
            for i in range(1, prev+1):
                x, v, w = word[i-1:i+2]
                z = b*b*x+w
                if v == p:
                    mod //= p
                    assert z % p == 0
                    b = (z//p-b) % mod
                else:
                    b = (z*pow(v, -1, mod)-b) % mod
            return b % p

        base = residue(r)
        slope = (residue(r+m)-base) % p
        if not slope:
            return None
        r += m*((target-base)*pow(slope, -1, p) % p)
        m *= p
        prev = j
    return r, m


def crt(word):
    s, m = 0, 1
    for p in sorted(set(word[1:-1])):
        hit = roots(word, p)
        if not hit:
            return None
        r, v = hit
        s += m*((r-s)*pow(m, -1, v) % v)
        m *= v
    return s


def check(word, s, n=12, *, precision=8):
    """Exact CRT replay followed by normalized input enclosures."""
    assert precision >= 8
    m = prod(word[1:-1])
    assert 0 <= s < m and 0 < min(word) and max(word) <= 1 << n
    scale = 1 << (3*len(word)+32)
    assert (m*scale).bit_length()+2 < 1 << n
    target = scale
    for x, v in reversed(list(zip(word, word[1:-1]))):
        target = isqrt(target*scale*v//x)
    lo, hi = target, target+1
    for i, (x, v) in enumerate(zip(word, word[1:])):
        assert (precision-1)*x <= precision*v <= (precision+1)*x and x != v
        assert (precision-1)*scale <= precision*lo <= precision*hi <= (precision+1)*scale
        if i+2 < len(word):
            c, rem = divmod(s*s*x+word[i+2], v)
            assert rem == 0
            m //= v
            s = (c-s) % m
            lo = lo*lo*x//(scale*v)-1
            hi = -((-hi*hi*x)//(scale*v))+1
    assert m == 1
    return target


def search(r, attempts=50000):
    rng = Random(263+r)
    for _ in range(attempts):
        start = rng.randrange(100, 370)
        pool = [p for p in range(start, start+start//10) if list(factors(p)) == [p]]
        if len(pool) < 3:
            continue
        pool = rng.sample(pool, 3)
        w = [rng.choice(pool)]
        for j in range(1, r):
            w.append(rng.choice([p for p in pool if p != w[-1] and (j != r-1 or p != w[0])]))
        if any(w == w[:i]*(r//i) for i in range(1, r)):
            continue
        s = crt(w*2+w[:2])
        if s is not None:
            return w, s
    return None


def examples():
    for r in range(2, 13):
        w, _ = search(r)
        yield f'period {r}', w*12+w[:2]
    for x, y in [(229, 233), (229, 241), (181, 193), (197, 181)]:
        yield f'alternating {x}/{y}', [x, y]*21
    w = [337, 349]*21
    w[20] = 353
    yield 'one defect', w


if __name__ == '__main__':
    for label, word in examples():
        s = crt(word)
        assert s is not None
        check(word, s)
        print(label, len(word)-2, 'edges, closure degree', phase(word[:-2])[0])
