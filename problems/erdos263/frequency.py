"""Exact finite re-entry counts and a separate model of the loss identities."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

from fixed import replay
from dyadic import witnesses

PRIMES = (2, 3, 5, 7, 11, 13)


def floors(values):
    out = list(values)
    for i in reversed(range(len(out)-1)):
        out[i] = min(out[i], out[i+1])
    return out


def switches(x, y, primes):
    return tuple(p for p in primes if x % p and not y % p)


def profile(values, primes, K):
    """Truncate the horizon at the final observation."""
    low = floors(values)
    stats = Counter()
    for i, (x, y) in enumerate(zip(values, values[1:])):
        incoming = switches(x, y, primes)
        outgoing = switches(y, x, primes)
        kept = low[i+1]-low[i]
        stats.update(steps=1, arrivals=len(incoming), exits=len(outgoing),
                     simultaneous=int(len(incoming) >= 2),
                     large=kept if kept > K else 0, raw=max(0, y-x-K),
                     refunded=max(0, y-x)-kept)
    assert stats['exits']-stats['arrivals'] == sum(
        (values[0] % p == 0)-(values[-1] % p == 0) for p in primes)
    return stats


def check(x, y, f, g, L):
    """Check all simultaneous entries against their old prime powers."""
    for p in PRIMES:
        if L % p or (x % p == 0) == (y % p == 0):
            continue
        power = p
        while not L % (power*p):
            power *= p
        assert not f % power
        if not y % p:
            assert not g % (p*power) and not (g*f) % (p*power*power)


def fixed_window(u, v, depth):
    # The seed denominator belongs to the initial LCM. No earlier prefix is assumed.
    L = v
    values = [u]
    for _ in range(depth):
        b = 1+(2*v+u)//(2*u)
        w = b*u-v
        f, g = gcd(b, L), gcd(w, b*v)
        y = values[-1]//u*w//f
        assert y*f == values[-1]//u*w
        check(values[-1], y, f, g, L)
        assert gcd(u, w//g) == 1
        L, u, v = L//f*b, w//g, b*v//g
        assert y*v == L*u
        values.append(y)
    return values


def census(limit=256):
    totals = Counter()
    for v in range(1, limit+1):
        primes = tuple(p for p in PRIMES if not v % p)
        for u in range(1, v+1):
            if gcd(u, v) != 1:
                continue
            for n in range(5):
                _, counts = replay(u, v, n)
                if counts[0]:
                    stats = profile(fixed_window(u, v, counts[0]), primes, 1)
                    totals.update(stats)
                    totals.update(windows=1, over_budget=int(stats['arrivals'] > len(primes)))
    return totals


def growing(s):
    """Admit each new prime at a level 1 mod p, preserving the multiplier."""
    primes, R = [2], 2
    p = 3
    while (R*p)**4+1 <= s:
        if all(p % q for q in primes):
            primes.append(p)
            R *= p
        p += 2
    return tuple(primes)


def model(start, stop, primes=None):
    """Finite portion of an infinite accounting model. No input b is claimed."""
    if start < 1 or stop <= start or (primes is not None and (
            2 not in primes or len(set(primes)) != len(primes))):
        raise ValueError('require increasing positive endpoints and distinct primes including 2')
    for s in range(start, stop):
        active = growing(s) if primes is None else primes
        R = prod(active)
        E, X = prod(switches(s, s+1, active)), prod(switches(s+1, s, active))
        f = E*X
        target = f*(s+1)
        peak = target-(target-s) % R
        x = s
        while x < peak:
            stride = R*isqrt(s)
            y = peak if peak-x < 2*stride else x+stride
            yield x, y, 1, 1
            x = y
        yield x, s+1, f, E*E


if __name__ == '__main__':
    print('census', dict(census()))
    for n, u, v, rows in witnesses():
        values = fixed_window(u, v, len(rows))
        print('seed', n, dict(profile(values, [p for p in PRIMES if not v % p], 1)))
    for s in (100, 400, 1600):
        edges = list(model(s, 2*s, (2, 3, 5)))
        values = [s]+[y for _, y, _, _ in edges]
        print('model', s, dict(profile(values, (2, 3, 5), 1)),
              'max rate', max(Fraction(f*y, x) for x, y, f, _ in edges))
