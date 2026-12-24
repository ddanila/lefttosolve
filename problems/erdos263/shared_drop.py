"""One strict descent meeting overlapping Locked263.drop deadlines."""
from math import gcd, isqrt, prod
from random import Random

S = 1 << 256
N = 160


def candidate(rng, center):
    # Heuristic only. The certificate checks divisions without primality.
    while True:
        p = (center + rng.randrange(1 << 21)) | 5
        p &= ~2
        if pow(2, (p-1)//2, p) == p-1:
            return p


def root(d, p):
    s = pow(d, (p+3)//8, p)
    if s*s % p != d:
        s = s*pow(2, (p-1)//4, p) % p
    if s*s % p == d:
        yield s
        yield -s % p


def evaluate(t, y, m):
    z, derivative = t, 1
    for x, v in zip(y, y[1:]):
        inv = pow(x, -1, m)
        derivative = derivative*(2*z+v)*inv % m
        z = z*(z+v)*inv % m
    return z, derivative


def lift(y, q):
    p = isqrt(y[-1])
    targets = {-q*q % p}
    for x, v in reversed(list(zip(y, y[1:]))):
        targets = {((r-v)*((p+1)//2)) % p for t in targets
                   for r in root((v*v+4*x*t) % p, p)}
        if not targets:
            return
    for t in sorted(targets):
        z, d = evaluate(t, y, p*p)
        if gcd(d, p) == 1:
            t -= p*(((z+q*q)//p)*pow(d, -1, p) % p)
            return (t+y[1])*pow(y[0], -1, p*p) % (p*p)


def build(seed=263, rises=12):
    rng = Random(seed)
    y, roots = [], []
    for i in range(2*rises+14):
        center = (1 << 61) + (i << 27)
        if i > rises:
            center -= 1 << 51
        for _ in range(5000):
            q = candidate(rng, center)
            if gcd(prod(y), q) != 1:
                continue
            if i >= 2:
                r = lift(y, q)
                if r is None:
                    continue
                roots.append(r)
            y.append(q*q)
            break
        else:
            raise ArithmeticError(i)
    return y, roots


def verify(y, roots, rises=12):
    assert len(roots) == len(y)-2 == 2*rises+12
    assert min(y) > 0 and max(y) < 1 << N
    for i, (x, v) in enumerate(zip(y, y[1:])):
        assert 7*x <= 8*v <= 9*x and x != v
        assert (v < x) == (i == rises)
        assert gcd(prod(y[:i+1]), v) == 1
        assert isqrt(x)**2 == x
    assert isqrt(y[-1])**2 == y[-1]
    # Forward verification of the congruence for each interior height.
    for j, b in enumerate(roots, 1):
        p = y[j]
        z = (b*y[0]-y[1]) % p
        for i in range(j):
            z = z*(z+y[i+1])*pow(y[i], -1, p) % p
        assert (z+y[j+1]) % p == 0

    # Choose the least CRT input at or above A_0 times target/S.
    target = S
    for x, v in reversed(list(zip(y, y[1:-1]))):
        target = isqrt(target*S*v//x)
    assert (S*prod(y)).bit_length() < 1 << N
    lo, hi = target, target+1
    d = 1 << (rises+13)
    k = rises+11
    assert 7*(1 << k) > d
    for i, (x, v) in enumerate(zip(y, y[1:])):
        assert 7*S <= 8*lo <= 8*hi <= 9*S
        if i < rises:
            # T = (1-1/d) X_0, e = 1/d in Locked263.drop.
            assert (d+1)*hi**4*x*x <= (d-1)*S**4*y[0]*v
            assert i+2+k <= len(roots)
            assert all(d*w >= (d-1)*y[0] for w in y[:rises+1])
            assert d*y[rises+1] < (d-1)*y[0]
        lo = lo*lo*x//(S*v)-1
        hi = -((-hi*hi*x)//(S*v))+1
    return target


if __name__ == '__main__':
    for seed in range(263, 268):
        print(seed, verify(*build(seed)), flush=True)
