"""Exact congruences forcing long runs of +3 in a protected interval."""
from math import gcd, lcm


def jacobi(a, n):
    if n <= 0 or n % 2 == 0:
        raise ValueError("positive odd modulus required")
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if n % 4 == a % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def extend(r, period, s, modulus):
    """Add the congruence x = s modulo a coprime modulus."""
    return (r + period*((s-r)*pow(period, -1, modulus) % modulus),
            period*modulus)


def pattern(length):
    """Return x mod P for length further rises starting at x, and local witnesses.

    The caller separately prescribes x = 1 mod 3 and x = -1 mod q.
    The first outgoing rise at x is forced by the protected level x+1.
    """
    if length < 1:
        raise ValueError("positive length required")
    base = 8*lcm(*range(1, 3*length+1))
    r, period = 0, 4
    witnesses = []
    for k in range(1, length):
        neg = base*k-1
        # Reserve the negative-step moduli before choosing the positive ones.
        r, period = extend(r, period, -3*k, neg)
        witnesses.append(neg)
    d = base*period
    while d % 3 == 0:
        d //= 3
    if d % 3 == 2:
        d *= 2
    pairs = []
    for k, neg in enumerate(witnesses, 1):
        pos = 8*d*(1+3*k)-1
        r, period = extend(r, period, -3*k, pos)
        pairs.append((neg, pos))
    while period <= 3*length+3:
        period *= 2
    return r, period, pairs


def check(length):
    r, period, pairs = pattern(length)
    assert r % 4 == 0 and period % 4 == 0 and gcd(period, 3) == 1
    assert 0 <= r < period and period > 3*length+3
    for k, (neg, pos) in enumerate(pairs, 1):
        assert period % (neg*pos) == (r+3*k) % (neg*pos) == 0
        assert jacobi(3, pos) == jacobi(6, pos) == -1
        assert all(jacobi(-3*d, neg) == -1 for d in range(1, 3*k+1))
    return period.bit_length()


def predecessors(p):
    """Normalized v/3 at u/3=1 that reach -1 at the next zero, modulo p."""
    allowed = {p-1}
    for i in range(p-1, 0, -1):
        inv = pow(i, -1, p)
        allowed = {w for w in range(1, p) if w*(i+1+w)*inv % p in allowed}
    return sorted(allowed)


def unique(limit):
    """Primes up to limit where the constant -1 orbit is forced."""
    from math import isqrt
    return [p for p in range(5, limit+1, 2)
            if all(p % d for d in range(3, isqrt(p)+1, 2))
            and predecessors(p) == [p-1]]


if __name__ == '__main__':
    for length in range(1, 11):
        print(length, check(length))
    print("unique through 1000", unique(1000))
