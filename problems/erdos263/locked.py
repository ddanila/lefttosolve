"""Fixed numerical lifts of the clean window. Only modular powers of A are needed."""
import json
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from clean_contrast import verify


def fixture():
    return json.loads(Path(__file__).with_name('clean_contrast.json').read_text())


def crt(y, roots):
    s, m = 0, 1
    for p, r in zip(y[1:-1], roots, strict=True):
        s += m * ((r-s)*pow(m, -1, p) % p)
        m *= p
    return s, m


def endpoint(n, delta, y):
    """Compute b_last modulo the pending height, even for nonunit divisors."""
    p = y[-1]
    # Keep only factors supported on primes of p. The others are units.
    m = p
    steps = []
    for v in reversed(y[1:-1]):
        unit = v
        while (g := gcd(unit, p)) != 1:
            unit //= g
        loss = v // unit
        steps.append((m, unit, loss))
        m *= loss
    b = (pow(2, 1 << n, m) + delta) % m
    for u, t, (m, unit, loss) in zip(y, y[2:], reversed(steps)):
        q, rem = divmod(b*b*u+t, loss)
        assert not rem
        b = (q*pow(unit, -1, m)-b) % m
    return b


@lru_cache(maxsize=64)
def dyadic_residue(n, m):
    return pow(2, 1 << n, m)


def full_endpoint(n, delta, y):
    """Independent check using the reserve recurrence and full product precision."""
    m = prod(y[1:])
    # First input is known directly. Each following input costs one divisor.
    b = (dyadic_residue(n, m)+delta) % m
    z = (b*y[0]-y[1]) % m
    for v, t in zip(y[1:-1], y[2:]):
        z = b*z % m
        b, r = divmod(z+t, v)
        assert not r
        m //= v
        b %= m
        z %= m
    return b


def next_height(b, u, v):
    r = -b*b*u % v
    return v+r if 2*r <= v else r


def replay(n, delta, prefix, limit=256, cross=False):
    y = prefix.copy()
    # Enclose b/A on a fixed grid. All corrections from -b/A² and t/(v A²)
    # are less than one grid unit while the input remains in its band.
    scale = 1 << 768
    assert n >= 10 and 0 <= delta and (delta*scale).bit_length() <= 1 << n
    lo, hi = scale, scale+1
    k = len(prefix)-2
    for i in range(k+limit+1):
        if 8*hi < 7*scale or 8*lo > 9*scale:
            return i-k, 'input', lo, hi
        if 8*lo < 7*scale or 8*hi > 9*scale:
            raise ArithmeticError('increase interval precision')
        if i == k+limit:
            return limit, 'survived', lo, hi
        u, v = y[i:i+2]
        if i >= k:
            b = endpoint(n, delta, y)
            if cross:
                assert b == full_endpoint(n, delta, y)
            t = next_height(b, u, v)
            if t == v or not 7*v <= 8*t <= 9*v:
                return i-k, 'height', b, t
            y.append(t)
        lo = lo*lo*u//(scale*v)-1
        hi = -((-hi*hi*u)//(scale*v))+1


def deadline_check(x, y):
    """Integer substitution in Locked263.drop with T=x-(y-x)/2."""
    a, d = 1 << 170, 1 << 166
    assert 7*(1 << 164) > d
    assert 0 < x < y < 3*x
    assert 2*(d+1)*(a+1)**4*x*x <= d*a**4*(3*x-y)*y
    return 166


def trials(count=16, cross=False):
    _, y, roots = fixture()
    deadline_check(*y[:2])
    s, m = crt(y, roots)
    for n in (450, 900, 1800):
        verify(n, y, roots)
        base = (s-pow(2, 1 << n, m)) % m
        for q in range(count):
            delta = base+q*m
            assert delta >= 2 and (y[0]**2*(1+8*delta)).bit_length() <= 1 << (n-1)
            yield n, q, replay(n, delta, y, cross=cross)


if __name__ == '__main__':
    for n, q, out in trials(cross=True):
        print(n, q, *out[:2], *(out[2:] if q == 0 else ()), flush=True)
