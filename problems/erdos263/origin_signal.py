"""Fixed-origin checks. A seed is never changed when extending its horizon."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod

from curvature import defect, controls
from plateau import alternating, differences, exact_window, invariant, lift, signal
from singleton import replay


def corrected(b):
    a, v, w = [Fraction(x*x, y) for x, y in zip(b, b[1:])]
    h = a*v*w-3*a*v+3*a-1
    s = signal(b)
    d = v-a
    assert 2*h == a*s+2*(a-1)**3+6*a*(a-1)*d+5*a*d*d
    return h, s


def observe(word, inputs):
    """Use one origin q and exact prefix products for the whole finite word."""
    assert len(inputs)+1 == len(word)
    x, y = word[:2]
    q = inputs[0]*x-y
    assert q > 0 and gcd(x, y) == 1
    p = ell = 1
    z = []
    eps = []
    rows = []
    for i, b in enumerate(inputs):
        x, y = word[i:i+2]
        assert b*x-y == q*p
        assert p % ell == 0
        c, g = p//ell, gcd(x, y)
        assert g % c == 0
        z.append(Fraction(p, b))
        eps.append(Fraction(y, b))
        assert x == q*z[-1]+eps[-1]
        rows.append((c, g))
        p *= b
        ell = lcm(ell, b)

    ds = differences(word)
    es = differences(ds)
    js = [invariant(x, d, e) for x, d, e in zip(word, ds, es)]
    for i in range(len(inputs)-3):
        a = inputs[i:i+4]
        x, y, u, v = word[i:i+4]
        c, g = rows[i]
        h, s = corrected(a)
        step = es[i+1]-es[i]
        assert js[i+1]-js[i] == -step*(y+u)
        assert step % g == 0 and es[i] % g == 0
        assert defect(x, y, u, v)*s > 0
        third = z[i+3]-3*z[i+2]+3*z[i+1]-z[i]
        assert third == z[i]*h
        scaled = q*third
        assert scaled-step == eps[i]-3*eps[i+1]+3*eps[i+2]-eps[i+3]
        assert 0 < scaled-step < Fraction(1, 2)
        assert scaled//c == step//c
        assert (h < 0) == (step < 0)
        loss = max(0, -third)/c
        if step < 0:
            assert 2*q*loss > 1
        if s > 0:
            left, right = (Fraction(j*j, k) for j, k in zip(a[:2], a[1:3]))
            if 1 < right < left <= 2:
                assert max(0, -h) <= 6*((left-1)**2-(right-1)**2)
        yield (step, c, g, js[i], (s > 0), loss)


def seeds():
    for label, word in controls():
        if label.startswith(('period', 'alternating', 'one defect')):
            yield label, word[:8], exact_window(word[:8])
    for n, b, x, y, depth in [(4, 72139, 9, 10, 7), (5, 4162207343, 26, 25, 3),
                               (5, 4141127173, 29, 28, 5),
                               (12, (1 << 4096)+309638506, 3793, 3792, 5),
                               (12, (1 << 4096)+1961397396, 3661, 3660, 5)]:
        w, _, why = replay(n, b, x, y, depth)
        assert why == 'limit'
        yield f'start {n} height {x}', w, lift(w, b)


def residue(seed, word):
    """Last input modulo the pending height, keeping all required divisors."""
    center, shift, offset = seed
    m = prod(word[1:])
    b = (center*pow(2, shift, m)+offset) % m
    for x, y, z in zip(word, word[1:], word[2:]):
        v, r = divmod(x*b*b+z, y)
        assert not r
        m //= y
        b = (v-b) % m
    return b


def continuation(n, seed, prefix, extra=12):
    """Replay the prescribed prefix and then use the forced centered residue."""
    center, shift, offset = seed
    scale = 1 << max(3*len(prefix)+extra+64, (1 << n)-shift)
    assert (1 << n) >= scale.bit_length()+2
    # floor(b_0 * scale / A_n) without expanding the power of two.
    cut = (1 << n) - (scale.bit_length()-1)
    assert shift >= cut and offset.bit_length() <= cut
    lo = center << (shift-cut)
    hi = lo+1
    word = list(prefix[:2])
    for i in range(len(prefix)-2+extra+1):
        if 8*hi < 7*scale or 8*lo > 9*scale:
            return word, 'input'
        assert 7*scale <= 8*lo and 8*hi <= 9*scale
        if i == len(prefix)-2+extra:
            return word, 'limit'
        x, y = word[-2:]
        b = residue(seed, word)
        step = (-x*b*b+y//2) % y-y//2
        if not step or 8*abs(step) > y:
            return word, 'height'
        z = y+step
        if i+2 < len(prefix):
            assert z == prefix[i+2]
        word.append(z)
        lo = lo*lo*x//(scale*y)-1
        hi = -((-hi*hi*x)//(scale*y))+1


def compressed(length, bits):
    """Certify signs and changes by integer bounds, never expand the late inputs."""
    n, seed, w = alternating(length, bits)
    full, why = continuation(n, seed, w)
    assert full[:len(w)] == w
    x, y = w[:2]
    assert n >= 6 and gcd(x, y) == 1
    # A_n > 64*max(w) and A_n > 256*max(w)^4. The band then gives
    # epsilon_i < 1/32, epsilon_{i+1} < epsilon_i/8 and sign recovery.
    assert (256*max(w)**4).bit_length() <= 1 << n
    steps = differences(differences(differences(w)))[:length-2]
    assert all(abs(t) == 4*abs(y-x) for t in steps)
    for i, t in enumerate(steps):
        a, b, c, d = w[i:i+4]
        assert gcd(a, b) == 1 and t*defect(a, b, c, d) > 0
    return n, len(steps), sum(t < 0 for t in steps), len(full)-len(w), why


def census():
    stats = Counter()
    for _, word, inputs in seeds():
        stats['origins'] += 1
        for step, c, g, _, pos, _ in observe(word, inputs):
            stats['steps'] += 1
            stats['negative'] += step < 0
            stats['zero'] += step == 0
            stats['different signs'] += pos != (step >= 0)
            stats['repeated'] += c > 1
            stats['gcd gain'] += g > 1
    return stats


if __name__ == '__main__':
    print(census(), flush=True)
    for k in (8, 16, 32, 64, 128, 256):
        print(k, compressed(k, 16), flush=True)
