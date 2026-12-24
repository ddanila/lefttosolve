"""Half-index histories followed by a long alternating tail, without expanding A."""
from math import gcd, isqrt, prod
from random import Random
from shared_drop import candidate, evaluate, root


def simple(y, height, p):
    """Return a simple reserve root at the final prime, or None."""
    targets = {-height % p}
    for x, v in reversed(list(zip(y, y[1:]))):
        targets = {((r-v)*((p+1)//2)) % p for t in targets
                   for r in root((v*v+4*x*t) % p, p)}
        if not targets:
            return None
    for t in sorted(targets):
        if gcd(evaluate(t, y, p)[1], p) == 1:
            return t


def build(n=48, seed=263, mixed=False):
    if n not in (48, 56, 64):
        raise ValueError("supported history lengths are 48, 56 and 64")
    rng = Random(seed)
    y, roots = [], []
    base = 1 << (n//2-1)
    for i in range(n+3):
        center = base + (i*base//(128*n) if i <= n else
                         base//(34 if i == n+1 else 48))
        for _ in range(50000):
            q = candidate(rng, center) if n >= 64 else ((center+rng.randrange(base//512)) & ~7) + 5
            if mixed:
                v = candidate(rng, center**2)
            else:
                if pow(2, (q-1)//2, q) != q-1:
                    continue
                v = q*q
            if gcd(prod(y), v) != 1:
                continue
            if i and 16*max(max(y), v) >= 17*min(min(y), v):
                continue
            if i == n+1 and 100*v <= 103*y[n]:
                continue
            if i == n+2 and not (100*v > 101*y[n] and 100*y[-1] < 103*v and y[-1] > v):
                continue
            if i >= 2:
                p = y[-1] if mixed else isqrt(y[-1])
                t = simple(y, v, p)
                if t is None:
                    continue
                if i == n+2:
                    u = simple(y+[v], y[-1], v if mixed else q)
                    if u is None:
                        continue
                roots.append(t)
            y.append(v)
            break
        else:
            raise ArithmeticError(i)
    return y, roots+[u]


def verify(n, y, roots):
    """Verify the simple roots permitting Hensel lifts for arbitrary tail length."""
    assert len(y) == n+3 and len(roots) == n+2 and n >= 32
    assert min(y) > 1 and max(y) < 1 << n
    assert 16*max(y) < 17*min(y)
    assert 100*y[-2] > 103*y[-3] and 100*y[-1] > 101*y[-3]
    assert 100*y[-2] < 103*y[-1] and y[-2] > y[-1]
    for j, v in enumerate(y):
        assert gcd(prod(y[:j]), v) == 1
        p = isqrt(v)
        if p*p != v:
            p = v
        assert p % 4 == 1
        if not j:
            continue
        if j > n:
            assert any(r*r % p == p-1 for r in root(p-1, p))
        z, d = evaluate(roots[j-1], y[:j+1], p)
        assert (z+y[j+1 if j+1 < len(y) else -2]) % p == 0 and gcd(d, p) == 1


def horizon(n, y, roots):
    """Sufficient precision inequalities for the symbolic family."""
    verify(n, y, roots)
    k = (1 << n)//(n+3)
    length = n+2+k
    # M < 2^(n*length), normalized errors grow by at most 4 per step.
    assert (n+2)*length+16 < 1 << n
    return k


def lift(prefix, next_height, t, exponent):
    """Lift the initial reserve and, at the two tail entries, a root of -1."""
    v = prefix[-1]
    p = isqrt(v)
    if p*p != v:
        p = v
    r = next(root(p-1, p)) if exponent > 1 else 0
    m = p
    while m < v**exponent:
        m = min(m*m, v**exponent)
        if exponent > 1:
            r = (r-(r*r+1)*pow(2*r, -1, m)) % m
        z, d = evaluate(t, prefix, m)
        t = (t-(z+next_height-v*r)*pow(d, -1, m)) % m
    return (t+prefix[1])*pow(prefix[0], -1, m) % m, m


def explicit(n, y, roots, k):
    """Produce congruences and independently verify every exact division."""
    assert 0 < k <= min(1024, horizon(n, y, roots))
    word = y+[y[-2+i%2] for i in range(k+1)]
    s, m = 0, 1
    for j, t in enumerate(roots, 1):
        extra = (k+1)//2 if j == n+1 else k//2 if j == n+2 else 0
        r, v = lift(y[:j+1], word[j+1], t, extra+1)
        s += m*((r-s)*pow(m, -1, v) % v)
        m *= v
    assert m == prod(word[1:-1])
    b, rem = s, m
    for x, v, w in zip(word, word[1:], word[2:]):
        c, r = divmod(b*b*x+w, v)
        assert not r
        rem //= v
        b = (c-b) % rem
    assert rem == 1
    # Least input in this class at or above A times target/S.
    S = 1 << (2*len(word)+32)
    target = S
    for x, v in reversed(list(zip(word, word[1:-1]))):
        target = isqrt(target*S*v//x)
    assert (m*S).bit_length() < 1 << n
    lo, hi = target, target+1
    for j, (x, v) in enumerate(zip(word, word[1:])):
        assert 15*S < 16*lo <= 16*hi and 14*hi < 15*S
        if j >= n:
            assert x >= y[n]+int(j > n)
            assert lo*x >= S*(y[n]+int(j > n))
        lo = lo*lo*x//(S*v)-1
        hi = -((-hi*hi*x)//(S*v))+1
    return m.bit_length(), target


def census(n, depth):
    """Group all starts by maximum initial height and reserve bit length."""
    from decisive import count
    groups = {}
    totals = [0]*(depth+1)

    def visit(word, first, last, step, weight):
        x, y = word[:2]
        k = len(word)-2
        for g in range(1, weight+1):
            # The positive initial reserve (b*x-y)*g is strictly increasing.
            a = first
            while a <= last:
                size = ((a*x-y)*g).bit_length()
                right = min(last, (((1 << size)-1)//g+y)//x)
                num = (right-a)//step+1
                key = (max(x, y)*g, size)
                row = groups.setdefault(key, [0]*(depth+1))
                row[k] += num
                totals[k] += num
                a += step*num

    assert count(n, depth, observe=visit) == totals
    return groups


if __name__ == '__main__':
    for n in (48, 56, 64):
        y, t = build(n)
        print(n, y[-3:], horizon(n, y, t), explicit(n, y, t, 64)[0], flush=True)
    for n, depth in ((3, 1), (4, 8), (5, 4)):
        groups = census(n, depth)
        print(n, len(groups), sorted(k for k, row in groups.items() if row[-1 if n == 5 else -2]))
