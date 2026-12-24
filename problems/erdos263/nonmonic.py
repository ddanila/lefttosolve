"""Finite trace enumeration for a fixed leading coefficient and resultant."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
import json
import os
import subprocess
import sys

from cubic_sieve import certificate, invariant, primes
from cubic_monic import possible


def square(n):
    return n >= 0 and isqrt(n)**2 == n


@lru_cache(None)
def factors(n):
    """Factor the small part locally. Use GP with proved primes for large remainders."""
    assert n > 0
    f = {}
    i = 2
    while i*i <= n and i <= 2000:
        while n % i == 0:
            f[i] = f.get(i, 0)+1
            n //= i
        i += 1
    if n > 1:
        if i*i > n:
            f[n] = 1
        else:
            gp = os.environ.get('GP', 'gp')
            code = f'default(factor_proven,1);m=factor({n});print(vector(matsize(m)[1],i,[m[i,1],m[i,2]]))\n'
            r = subprocess.run([gp, '-fq'], input=code, capture_output=True,
                               text=True, check=True)
            assert not r.stderr, r.stderr
            extra = dict(json.loads(r.stdout))
            assert prod(p**e for p, e in extra.items()) == n
            f.update(extra)
    return f


def divisors(n):
    ds = [1]
    for p, e in factors(n).items():
        ds = [d*p**k for d in ds for k in range(e+1)]
    return ds


def trace_rows(a, r):
    """Yield (3 A^2 u, |108 A^3 v|) at every possible integral trace."""
    s = a*a
    assert a > 0 and r and s*s+4*r
    for d in divisors(16*s*s*abs(s*s+4*r)):
        for D in (d, -d):
            N = D-s
            if not square(r*N):
                continue
            for w in {2*a*isqrt(r*N), -2*a*isqrt(r*N)}:
                U, rem = divmod(N*N-6*s*N-3*s*s-4*w, 4*D)
                if rem or (N-2*U-3*s) % 2:
                    continue
                t = (N-2*U-3*s)//2
                assert w == t*t-U*U-4*s*U-3*s*s
                x = -4*U-12*s
                y2 = x**3+9*s*x*x+432*s*r
                if square(y2):
                    yield U, isqrt(y2)


@lru_cache(maxsize=8)
def b_classes(a):
    out = {}
    for b in range(3*a):
        out.setdefault((-b*b) % (3*a), []).append(b)
    return out


def reconstruct(a, U, y):
    for b in b_classes(a).get(U % (3*a), []):
        c = (U+b*b)//(3*a)
        for Y in {y, -y}:
            d, rem = divmod(Y-8*b**3+36*a*b*c, 108*a*a)
            if not rem and gcd(a, b, c, d) == 1:
                yield a, b, c, d


def singular(a):
    """q=m/(3A). Both second norms are negative for |q| >= 4."""
    assert a % 2 == 0
    for m in range(-12*a+1, 12*a):
        U, rem = divmod(-m*m-15*a*a, 4)
        if rem or 2*U == -3*a*a:
            continue
        y = abs(m*(m*m+9*a*a))
        # y = |108 A^3 v| with v = -q(q^2+1)/4.
        yield U, y


def layers(a):
    """Include all valuations through 2 v_p(A)+3 at repeated primes."""
    choices = [[-1, 1]]
    f = factors(a)
    for p in set(f) | {2, 3}:
        e = f.get(p, 0)
        if e > 1:
            exponents = range(2*e+4)
        elif p == 2:
            exponents = [2] if e else [0]
        elif p == 3:
            exponents = [0, 1, 3, 4, 5] if e else [0, 3]
        else:
            exponents = [0, 1, 2]
        choices.append([p**j for j in exponents])
    for xs in product(*choices):
        r = prod(xs)
        if admissible(a, r):
            yield r


def admissible(a, r):
    return ((not a % 2 or r % 8 in (3, 5, 7)) and
            (not a % 5 or r % 5 in (1, 2, 3)))


def cases(a, shared=False):
    """All possible I when gcd(A,B)=1, or for squarefree A with arbitrary B."""
    choices = [[-1, 1], [4] if a % 2 == 0 else [1]]
    for p, e in factors(a).items():
        if shared:
            assert e == 1
            if p == 3:
                choices.append([1, 3, 27, 81, 243])
            elif p > 3:
                choices.append([1, p, p*p])
    if a % 3:
        choices.append([1, 27])
    for xs in product(*choices):
        r = prod(xs)
        if admissible(a, r):
            yield r


def profiles(a, r, shared=False):
    source = singular(a) if a**4+4*r == 0 else trace_rows(a, r)
    for U, y in sorted(set(source)):
        for row in reconstruct(a, U, y):
            if shared or gcd(a, row[1]) == 1:
                assert invariant(row) == r
                yield row


def targets():
    return sorted(set(range(1, 101)) | {2**k for k in range(1, 17)} |
                  {i for i in range(2, 501) if len(factors(i)) == 1})


def crosscheck(path):
    """Compare exact GP first squares with recovery up to integral translation."""
    @lru_cache(None)
    def rows(a, r):
        return set(profiles(a, r, True))
    counts = Counter()
    with open(path) as src:
        for line in src:
            if not line.startswith('['):
                continue
            row, level = json.loads(line)
            if not level:
                continue
            a, b, c, d = row
            r = invariant(row)
            j = -(b//(3*a))
            shifted = (a, b+3*a*j, c+2*b*j+3*a*j*j, d+c*j+b*j*j+a*j**3)
            if a**4+4*r == 0:
                # The singular parameter bound used the second square too.
                assert level == 1
                counts['singular'] += 1
            else:
                assert shifted in rows(a, r)
                counts['recovered'] += 1
    assert counts == {'recovered': 4642, 'singular': 1704}
    print(counts)


def campaign(log=None):
    expected = {"coprime": (187, 387, 287, 287),
                "squarefree": (131, 1250, 393, 343),
                "repeated": (56, 3685, 1452, 1366)}
    ps = primes(251)
    for mode in ("coprime", "squarefree", "repeated"):
        shared = mode != "coprime"
        total = Counter()
        for a in targets():
            repeated = any(e > 1 for e in factors(a).values())
            if shared and repeated != (mode == "repeated"):
                continue
            total['A'] += 1
            for r in (layers(a) if shared else cases(a)):
                total['curves'] += 1
                for row in profiles(a, r, shared):
                    total['profiles'] += 1
                    w = certificate(row, ps)
                    if w:
                        total[w[0]] += 1
                        if log:
                            print(json.dumps([mode, r, row, w]), file=log)
                    elif any(not possible(row, m) for m in (4, 8, 9, 16, 25)):
                        total['power'] += 1
                    else:
                        print('review', row, r)
                        total['review'] += 1
        print(mode, total, flush=True)
        assert not total['review'] and not total['power']
        assert tuple(total[k] for k in ('A', 'curves', 'profiles', 'backward')) == expected[mode]


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--crosscheck':
        crosscheck(sys.argv[2])
    elif len(sys.argv) > 1:
        with open(sys.argv[1], 'x') as out:
            campaign(out)
    else:
        campaign()
