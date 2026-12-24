"""Independent finite witnesses for the irreducible output of cubic_field.gp."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from math import gcd, isqrt
import sys


def depressed(row):
    a, b, c, d = row
    return (Fraction(3*a*c-b*b, 3*a*a),
            Fraction(27*a*a*d-9*a*b*c+2*b**3, 27*a**3))


def value(row, t):
    a, b, c, d = row
    return ((a*t+b)*t+c)*t+d


def invariant(row):
    a, b, c, d = row
    return (a**4+6*c*a**3+(-2*b*b+9*c*c+27*d*d)*a*a
            +(-6*c*b*b-18*d*c*b+4*c**3)*a+b**4+4*d*b**3-c*c*b*b)


@lru_cache(None)
def tables(p):
    sq = [[] for _ in range(p)]
    for i in range(p):
        sq[i*i % p].append(i)
    return sq


def backward(word, p):
    """All possible z at the left endpoint. Require nonsingular divisors."""
    states = {-word[-1] % p}
    assert word[-2] == 0
    inv2 = (p+1)//2
    for i in reversed(range(len(word)-2)):
        x, y = word[i:i+2]
        assert x
        states = {((r-y)*inv2) % p for z in states
                  for r in tables(p)[(y*y+4*x*z) % p]}
    return states


def forward(word, p):
    """Enumerate all starting inputs by the original edge, independently of z."""
    x, y, z = word[-3:]
    states = set(range(p))
    for j in range(len(word)-3):
        a, b, c = word[j:j+3]
        inv = pow(b, -1, p)
        states = {((a*u*u+c)*inv-u) % p for u in states}
    return {u for u in states if (x*u*u+z) % p == 0}


def primes(bound):
    return [p for p in range(3, bound+1, 2)
            if all(p % i for i in range(2, isqrt(p)+1))]


def certificate(row, ps, depth=6):
    for p in ps:
        residues = [value(row, k) % p for k in range(p)]
        for k, x in enumerate(residues):
            if x:
                continue
            if residues[(k+1) % p] == 0:
                return ('adjacent', p, k, 0)
            for j in range(1, depth+1):
                if not residues[(k-j) % p]:
                    break
                word = [residues[i % p] for i in range(k-j, k+2)]
                if not backward(word, p):
                    assert not forward(word, p)
                    return ('backward', p, k, j)
    return None


def audit(path, bound=251, output=None):
    counts, shapes, failures = Counter(), set(), []
    ps = primes(bound)
    with open(path) as f:
        assert next(f).startswith('trace equation ')
        for line in f:
            if line.startswith('done '):
                break
            row, level = json.loads(line)
            r = abs(invariant(row))
            assert r
            while (g := gcd(r, 6*gcd(*row[:2]))) > 1:
                r //= g
            assert r == 1
            if level >= 2:
                shapes.add(depressed(row))
            witness = certificate(row, ps)
            if output:
                print(json.dumps([row, level, witness]), file=output)
            if witness is None:
                failures.append(row)
            counts[level, witness[-1] if witness else None] += 1
        else:
            raise ValueError('incomplete GP output')
    return counts, shapes, failures


if __name__ == '__main__':
    with open(sys.argv[2], 'w') as out:
        counts, shapes, failures = audit(sys.argv[1], output=out)
    print(sum(counts.values()), counts, shapes, len(failures), failures[:5])
    if len(sys.argv) > 3:
        expected = {20: (2540, 532, 2), 50: (13998, 2238, 4), 100: (40584, 6342, 4)}[int(sys.argv[3])]
        assert tuple(sum(v for (k, _), v in counts.items() if k == i)
                     for i in range(3)) == expected
        assert shapes == {(Fraction(-19, 16), Fraction(1, 32))}
        assert not failures and sum(counts.values()) == sum(expected)
