"""Finite exact audits of permanent-rise candidates and prime reuse."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

from decisive import count
from frontier import evaluate, predecessors
from test_reduced import block, step


def hybrid(n, split, depth, *, observe=None):
    """Enumerate progressions to split, then follow each forced continuation."""
    if not 0 <= split <= depth:
        raise ValueError('require 0 <= split <= depth')
    hits = [0]*(depth+1)
    ends = Counter()
    best = {}
    bands = [(7 << ((1 << (n+j))-3), 9 << ((1 << (n+j))-3))
             for j in range(depth+1)]

    def record(k, start, path):
        if k not in best or path[-1]*best[k][1][0] > best[k][1][-1]*path[0] or (
                path[-1]*best[k][1][0] == best[k][1][-1]*path[0] and start < best[k][0]):
            best[k] = (start, path)

    def follow(word, first, last, stride, weight):
        if len(word) != split+2:
            return
        # No continuation to inspect. The entire progression has the
        # same gain and its first member wins any tie on starting input.
        if split == depth and observe is None:
            ends[depth, 'limit'] += weight*((last-first)//stride+1)
            record(depth, first, word)
            return
        for start in range(first, last+1, stride):
            b = evaluate(start, word)
            x, y = word[-2:]
            path = word
            k = split
            while k < depth:
                lo = (7*y+7)//8
                z = lo + (-x*(b % y)**2-lo) % y
                if 8*z > 9*y or z == y:
                    reason = 'height'
                    break
                c = (x*b*b+z)//y-b
                left, right = bands[k+1]
                if not left <= c <= right:
                    reason = 'input'
                    break
                k += 1
                hits[k] += weight
                b, x, y = c, y, z
                path += (z,)
            else:
                reason = 'limit'
            ends[k, reason] += weight
            if observe is not None:
                observe(start, path, weight, reason)
            # At each achieved depth keep the largest gross gain,
            # breaking ties by the least starting input.
            record(k, start, path)
    levels = count(n, split, observe=follow)
    hits[:split+1] = levels
    return hits, ends, best


def audit(n, u, v, depth, *, L=1, q=None, K=1):
    """Follow a fixed reduced tail with a specified prefix LCM and clearing factor.

    Each row describes the edge starting at i. The endpoint U is also
    included in the observed suffix minima. No infinite minimum is assumed.
    """
    if q is None:
        q = v
    if min(u, v, L, q, K) <= 0 or gcd(u, v) != 1 or q*L % v:
        raise ValueError('invalid reduced seed or clearing factor')
    rows = []
    a = 1 << (1 << n)
    U = q*L*u//v
    gain, cost, initial = Fraction(1), 1, u*U
    reason = 'limit'
    for i in range(n, n+depth):
        b = 1+(2*v+u)//(2*u)
        if not 7*a <= 8*b <= 9*a:
            reason = 'input'
            break
        delta = (b-1)*u-v
        if not delta or 8*abs(delta) > u:
            reason = 'height'
            break
        x, y, g = step(u, v, b)
        f = gcd(L, b)
        P = lcm(L, b)
        V, rem = divmod(q*P*x, y)
        assert not rem and f*V+q*L == b*U
        ratio = Fraction(g*x, u)
        gain *= ratio
        cost *= f*g
        assert gain**2*initial == cost*x*V
        lost = gcd(L, U)//gcd(L, gcd(U, V))
        entered = gcd(L, V)//gcd(L, gcd(U, V))
        rows.append(dict(i=i, u=u, v=v, U=U, b=b, L=L, B=Fraction(b, a),
                         W=Fraction(L, b), delta=delta, rate=ratio, g=g, f=f,
                         gain=gain, cost=cost, jump=V-U, large=V-U > K,
                         removed=lost, added=entered, next_U=V))
        u, v, L, U, a = x, y, P, V, a*a
    floor = U
    for row in reversed(rows):
        row['retained'] = max(0, floor-row['U'])
        floor = min(row['U'], floor)
        row['finite_low'] = floor
    return rows, reason


def prime_word(n, word):
    """CRT construction for prescribed pairwise coprime heights.

    Each modulus determines a residue of the initial denominator by
    following all earlier steps in that residue ring. Locate the first
    lift reaching terminal normalized denominator at least one.
    """
    if len(word) < 2 or any(x == y or not 7*x <= 8*y <= 9*x
                            for x, y in zip(word, word[1:])):
        raise ValueError('invalid word')
    residue, modulus = 0, 1
    for i, p in enumerate(word[:-1]):
        if gcd(p, modulus) != 1 or gcd(p, word[i+1]) != 1:
            raise ValueError('non-coprime heights')
        candidates = list(range(1, p))
        for x, y in zip(word[:i], word[1:i+1]):
            inv = pow(x, -1, p)
            candidates = [s*(s+y)*inv % p for s in candidates]
        if -word[i+1] % p not in candidates:
            return None
        r = 1+candidates.index(-word[i+1] % p)
        residue += modulus*((r-residue)*pow(modulus, -1, p) % p)
        modulus *= p

    a = 1 << (1 << n)

    def reaches(t):
        v = residue + t*modulus
        scale = a
        for x, y in zip(word, word[1:]):
            b, rem = divmod(v+y, x)
            assert not rem
            if b > 2*scale:
                return True
            if 2*b < scale:
                return False
            v *= b
            scale *= scale
        return v >= scale*word[-1]

    low, high = 0, 2*a*word[0]//modulus+1
    if reaches(low) or not reaches(high):
        return None
    while low+1 < high:
        mid = (low+high)//2
        if reaches(mid):
            high = mid
        else:
            low = mid
    v = residue + high*modulus
    rows, _ = audit(n, word[0], v, len(word)-1)
    if [word[0]]+[r['next_U'] for r in rows] != list(word) or any(r['cost'] != 1 for r in rows):
        return None
    return v


def adversarial(n, pool, depth):
    """Extend every surviving prime word, preferring large clean gains."""
    best = None
    checked = 0

    def visit(word):
        nonlocal best, checked
        if len(word) > 1:
            checked += 1
            v = prime_word(n, word)
            if v is None:
                return
            rows, _ = audit(n, word[0], v, len(word)-1)
            score = (len(rows), rows[-1]['gain'], min(r['jump'] for r in rows),
                     -max(abs(r['B']-1) for r in rows))
            if best is None or score > best[0]:
                best = (score, word, v)
        if len(word) <= depth:
            for x in pool:
                if x > word[-1] and 8*x <= 9*word[-1]:
                    visit(word+(x,))
    for x in pool:
        visit((x,))
    return checked, best


def control(n, length, u, d):
    seed = next(block(n, length, u, d))
    return audit(n, u, seed[1], length)


def history(n, b, x, y):
    return list(predecessors(n, b*x-y, x))


if __name__ == '__main__':
    for n, split, depth in [(3, 0, 1), (4, 3, 8), (5, 5, 17)]:
        counts, ends, best = hybrid(n, split, depth)
        j = max(best)
        start, word = best[j]
        print(n, counts, 'deepest', start, word, 'predecessors', history(n, start, *word[:2]))
        print('termination', sorted(ends.items()))
    print(adversarial(8, [101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
                          151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199], 7))
