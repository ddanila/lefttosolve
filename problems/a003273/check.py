#!/usr/bin/env python3
"""Compare shifted nonnegative indices, signed triples, and A003273."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import runpy
import sys


def shifted(n, p, q, r):
    # For small n mirror the entire cube, with no sign multiplicities.
    return sum(p*(a-n)**2 + q*(b-n)**2 + r*(c-n)**2 == n
               for a, b, c in product(range(2*n+1), repeat=3))


def signed(limit, p, q, r):
    # Enumerate signed solutions once across all targets.
    result = Counter()
    def indices(m, v):
        d = isqrt(m // v)
        return range(-d, d+1)
    for x in indices(limit, p):
        a = p*x*x
        for y in indices(limit-a, q):
            b = a + q*y*y
            result.update(b + r*z*z for z in indices(limit-b, r))
    return result


def core(n):
    assert n > 0
    d = 2
    while d*d <= n:
        while n % (d*d) == 0:
            n //= d*d
        d += 1
    return n


def arithmetic(bfile=None):
    limit = 10000
    forms = [(2, 1, 32), (2, 1, 8), (8, 2, 64), (8, 2, 16)]
    A, B, C, D = tables = [signed(limit, *f) for f in forms]
    for f, table in zip(forms, tables):
        for n in range(25):
            assert table[n] == shifted(n, *f)
    assert all(t[0] == 1 for t in tables)
    assert (A[1], B[1]) == (2, 2)
    assert (C[2], D[2]) == (2, 2)
    assert (A[5], B[5], C[6], D[6]) == (0, 0, 0, 0)
    def test(n):
        return 2*A[n] == B[n] if n % 2 else 2*C[n] == D[n]
    terms = [n for n in range(1, limit+1) if test(core(n))]
    sqfree = [n for n in terms if core(n) == n]
    assert len(terms) == 5742 and terms[:3] == [5, 6, 7]
    print('100 full cubes,', len(sqfree), 'squarefree hits and', len(terms), 'total')
    if bfile:
        data = bfile.read_bytes()
        assert sha256(data).hexdigest() == '5f1003770910ff16485f973d6a33f0dda5685ca635893cca36d26ac95ea003df'
        rows = [tuple(map(int, line.split())) for line in data.splitlines() if line.strip()]
        assert rows == list(enumerate(terms, 1))
        print('Matched every index and value in the OEIS table')


def compare(source):
    here = Path(__file__).resolve().parent
    other = here.parent/'a006991-c2'
    a = runpy.run_path(str(other/'check.py'))
    bridge = (other/'Comparison.lean').read_text()
    a['verify'](source, bridge)
    text = (here/'Implication.lean').read_text()
    assert 'Converses ↔ (type_of% @OMA.S_oeis_a003273.main)' in text
    assert 'import Comparisons.Tunnell' in text
    claims = text.split('def Converses : Prop :=', 1)[1].split('theorem compare', 1)[0].strip()
    assert claims.count('∀') == 2 and claims in bridge
    print('Both converse statements agree with the verified external signatures')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    arithmetic(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    if len(sys.argv) > 2:
        compare(Path(sys.argv[2]))
