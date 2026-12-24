"""Finite cubic tests on the same origin. All arithmetic is integral."""
from functools import lru_cache
from itertools import product
from math import gcd, prod

from origin_signal import continuation, seeds
from plateau import alternating, differences


def height(x, d, e, a, k):
    return x + d*k + e*k*(k-1)//2 + a*k*(k-1)*(k-2)//6


def period(m):
    # All three nonconstant binomial coefficients vanish modulo m.
    return m*gcd(6, m)


def roots(coeff, m):
    return [k for k in range(period(m)) if height(*coeff, k) % m == 0]


def edges(state, a, m):
    """Solve even singular rows. The last coordinate is the actual input."""
    x, d, e, b = state
    y, f = (x+d) % m, (d+e) % m
    r = (b*b*x+y+f-b*y) % m
    g = gcd(y, m)
    if r % g:
        return
    step = m//g
    c = (r//g * pow(y//g, -1, step)) % step
    for j in range(c, m, step):
        yield y, f, (e+a) % m, j


@lru_cache(None)
def sides(m, a):
    """Maximal incoming and outgoing sets for unit inputs on a cubic tail."""
    states = {s for s in product(range(m), repeat=4) if gcd(s[3], m) == 1}
    out = {s: states.intersection(edges(s, a, m)) for s in states}

    def fix(incoming):
        old = states
        while True:
            if incoming:
                new = {t for s in old for t in out[s]}
            else:
                new = {s for s in old if not out[s].isdisjoint(old)}
            if new == old:
                return frozenset(old)
            old = new
    return fix(True), fix(False)


def join(m, a, c):
    left, right = sides(m, a)[0], sides(m, c)[1]
    heights = {s[:3] for s in left} & {s[:3] for s in right}
    return len(heights), len({s[:3] for s in left & right})


def backward(coeff, m, k, depth):
    """Possible inputs at k-depth with a prescribed height root at k."""
    assert height(*coeff, k) % m == 0 and depth > 0
    values = set(range(m))
    for j in range(k-1, k-depth-1, -1):
        x, y, z = (height(*coeff, j+i) for i in range(3))
        values = {b for b in range(m) if any(
            (x*b*b+z-(b+c)*y) % m == 0 for c in values)}
    return values


def replay(word, first, m):
    """Replay b modulo m by retaining each pending divisor before division."""
    mod = m*prod(word[1:-1])
    center, shift, offset = first
    b = (center*pow(2, shift, mod)+offset) % mod
    prefix = 1
    q = (word[0]*b-word[1]) % m
    d = differences(word)
    e = differences(d)
    a = differences(e)
    last = None
    for i, (x, y, z) in enumerate(zip(word, word[1:], word[2:])):
        assert (b*x-y-q*prefix) % m == 0
        state = x % m, d[i] % m, e[i] % m, b % m
        if last is not None:
            assert state in edges(last, a[i-1], m)
            assert height(*last[:3], a[i-1], 3) % m == z % m
        last = state
        prefix = prefix*b % m
        mod //= y
        c, rem = divmod(b*b*x+z, y)
        assert not rem
        b = (c-b) % mod
    assert (b*word[-2]-word[-1]-q*prefix) % m == 0
    return len(a)


def controls():
    moduli = (2, 3, 4, 5, 7, 8, 9, 25)
    rows = list(seeds())
    count = 0
    for _, word, inputs in rows:
        for m in moduli:
            size = replay(word, (inputs[0], 0, 0), m)
        count += size
    n, seed, word = alternating(256, 16)
    full, why = continuation(n, seed, word)
    assert full == word and why == 'height'
    for m in moduli:
        assert replay(word, seed, m) == 255
    return len(rows), count, len(word)-2


def scan(moduli):
    """Screen monic depressed cubics without integer roots."""
    cases = {(a, b) for a, b in product(range(-12, 13), repeat=2)
             if all(k**3+a*k+b for k in range(-12, 13))}
    result = [len(cases)]
    for m in moduli:
        incoming, outgoing = sides(m, 6 % m)
        feasible = {s[:3] for s in incoming & outgoing}
        cases = {(a, b) for a, b in cases if (b % m, (a+1) % m, 6 % m) in feasible}
        result.append(len(cases))
    return result, sorted(cases)


if __name__ == '__main__':
    print('fixed origins, third differences, alternating edges', controls())
    for m in (3, 4, 5, 7, 8, 9):
        print('join 1 to 2', m, join(m, 1, 2))
    print(scan((2, 3, 4, 5, 7, 8, 9, 11, 13)))
