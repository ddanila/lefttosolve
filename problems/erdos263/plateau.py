"""Finite exact tests for variable second differences and four-input signs."""
from fractions import Fraction
from itertools import product
from math import gcd, prod, lcm, isqrt

from curvature import audit, controls, defect, staircase
from moving_phase import check, crt
from singleton import replay, determinant


def invariant(x, d, e):
    return d*d-e*d-2*e*x


def graph(modulus, e):
    """Edges on (X_i, D_i, b_i) modulo modulus, allowing singular rows."""
    p = modulus
    out = {}
    for x, d, b in product(range(p), repeat=3):
        y, f = (x+d) % p, (d+e) % p
        r = (b*b*x+y+f-b*y) % p
        g = gcd(y, p)
        if r % g:
            continue
        m = p//g
        c = (r//g*pow(y//g, -1, m)) % m
        out[x, d, b] = {(y, f, j) for j in range(c, p, m)}
    return out


def sides(modulus, e):
    """States admitting arbitrarily long incoming and outgoing constant-e runs."""
    edges = graph(modulus, e)
    def fix(incoming):
        states = set(product(range(modulus), repeat=3))
        depth = 0
        while True:
            if incoming:
                new = {v for u in states for v in edges.get(u, ())}
            else:
                new = {u for u, vs in edges.items() if not vs.isdisjoint(states)}
            if new == states:
                return states, depth
            states = new
            depth += 1
    return fix(True), fix(False)


def joins(p):
    table = [sides(p, e) for e in range(p)]
    depth = max(k for pair in table for _, k in pair)
    return depth, [[len(a[0][0] & b[1][0]) for b in table] for a in table]


def signal(b):
    a, v, w = [Fraction(x*x, y) for x, y in zip(b, b[1:])]
    return 2*v*w-5*v*v+4*a*v-a*a


def lift(word, b):
    """Recover consecutive denominators, checking every edge over the integers."""
    result = [b]
    for x, y, z in zip(word, word[1:], word[2:]):
        c, r = divmod(b*b*x+z, y)
        assert not r
        b = c-b
        result.append(b)
    return result



def propagate(p, word):
    """One continuous denominator history across all supplied second differences."""
    edges = {e: graph(p, e) for e in set(word)}
    states = set(product(range(p), repeat=3))
    for e in word:
        states = {v for u in states for v in edges[e].get(u, ())}
    return states


def differences(word):
    return [y-x for x, y in zip(word, word[1:])]


def verify(word):
    jumps = differences(word)
    e = differences(jumps)
    j = [invariant(x, d, t) for x, d, t in zip(word, jumps, e)]
    for i, h in enumerate(differences(e)):
        x, y, z, w = word[i:i+4]
        assert j[i+1]-j[i] == -h*(y+z)
        f = defect(x, y, z, w)
        if abs(f-2*x*x*y*h) < x*x*y and h:
            assert f*h > 0 and abs(f) > x*x*y*abs(h)


def exact_window(word, n=9):
    """Choose one actual denominator in the CRT class near the radical target."""
    s = crt(word)
    assert s is not None
    target = check(word, s, n)
    m = prod(word[1:-1])
    center = (target << (1 << n)) >> (3*len(word)+32)
    b = center+(s-center) % m
    assert 7*(1 << (1 << n)) <= 8*b <= 9*(1 << (1 << n))
    assert replay(n, b, *word[:2], len(word)-2) == (tuple(word), None, 'limit')
    return lift(word, b)


def signs(word, inputs):
    """Return signs from the four-input test and count weighted changes."""
    out = []
    paid = 0
    for i in range(len(inputs)-3):
        x, y, z, w = word[i:i+4]
        f = defect(x, y, z, w)
        q = signal(inputs[i:i+4])
        assert abs(x*x*y*y*q-f) < 1 and f*q > 0
        out.append(1 if q > 0 else -1)
        h = w-3*z+3*y-x
        if h and abs(f-2*x*x*y*h) < x*x*y:
            assert abs(h) < y*abs(q)
            paid += 1
    return out, paid


def reversal_cost(word, inputs):
    """Longest run of successive reversals with vanishing determinants and no gcd gain."""
    seq, _ = signs(word, inputs)
    best = run = 0
    for i, (a, b) in enumerate(zip(seq, seq[1:])):
        block = word[i:i+5]
        if (a*b < 0 and determinant(block) == 0
                and all(gcd(v, u) == 1 for v, u in zip(block, block[1:]))):
            run += 1
            best = max(best, run)
        else:
            run = 0
    return best


def blind_spot(moduli, length):
    """Height-only word with shared b=1 through every modular transition."""
    m = lcm(*moduli)
    x, d = 10000*m+1, 200*m
    w = [x, x+d]
    for e in (m, 2*m, 3*m):
        for _ in range(length):
            d += e
            w.append(w[-1]+d)
    return w


def alternating(length, bits):
    """Certify length edges at precision 2^-bits without expanding the late inputs."""
    assert length >= 2 and bits >= 3
    a = (1 << (bits+2))+2
    x, y = a*a+1, (a+2)**2+1
    assert gcd(x, y) == 1
    word = ([x, y]*(length+2))[:length+2]
    s, m = 0, 1
    for j in range(length):
        v = word[j+1]
        # At stage j the legal progression has stride m. Evaluate two
        # representatives, discarding one denominator factor on each edge.
        def endpoint(b):
            mod = m*v
            for i in range(j):
                u, t = word[i:i+2]
                z, r = divmod(u*(b*b+1), t)
                assert r == 0
                mod //= t
                b = (z-b) % mod
            return b % v
        base = endpoint(s)
        step = (endpoint(s+m)-base) % v
        target = a if v == x else a+2
        s += m*((target-base)*pow(step, -1, v) % v)
        m *= v

    scale = 1 << (3*length+bits+32)
    center = scale
    for i in reversed(range(length)):
        center = isqrt(center*scale*word[i+1]//word[i])
    n = max((m*scale).bit_length().bit_length(), y.bit_length())
    shift = (1 << n)-(scale.bit_length()-1)
    assert shift >= m.bit_length() and y <= 1 << n
    # The actual input is center*2^shift+offset. Keep it compressed.
    lower = center*pow(2, shift, m) % m
    offset = (s-lower) % m
    u = (lower+offset) % m
    lo, hi = center, center+1
    for j in range(length+1):
        assert scale-(scale >> bits) < lo <= hi < scale+(scale >> bits)
        if j == length:
            break
        t, v = word[j:j+2]
        assert 8*abs(t-v) <= t
        z, r = divmod(t*(u*u+1), v)
        assert not r and gcd(u, v) == 1
        m //= v
        u = (z-u) % m
        lo = lo*lo*t//(scale*v)-1
        hi = -((-hi*hi*t)//(scale*v))+1
    assert m == 1
    return n, (center, shift, offset), word


if __name__ == '__main__':
    for p in (2, 3, 4, 5, 7, 8, 9, 11, 13):
        depth, table = joins(p)
        print(p, depth, 'empty pairs', sum(row.count(0) for row in table))
    for k in (2, 3, 8, 32, 256):
        print('middle length', k, 'survivors',
              len(propagate(3, [1]*4+[0]*k+[2]*2)))
    totals = [0, 0, 0]
    for label, word in controls():
        verify(word)
        if label.startswith(('period', 'alternating', 'one defect')):
            w = word[:8]
            inputs = exact_window(w)
            seq, paid = signs(w, inputs)
            assert seq == audit(w)[:len(seq)]
            totals[0] += len(seq)
            totals[1] += paid
            totals[2] = max(totals[2], reversal_cost(w, inputs))
    print('signs, weighted changes, longest free reversal run', totals)
    verify(list(staircase(65536)))
    for length, bits in [(8, 4), (64, 8), (256, 16)]:
        n, b, _ = alternating(length, bits)
        print('alternating edges, precision bits, start, input bits', length, bits, n, b[0].bit_length()+b[1])
