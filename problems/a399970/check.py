"""Cross-check A399970 and the complete exceptional Pell line.

By default no inputs are needed. Pass the original release ZIP as the
sole argument to compare the line and audit the interval cover as well.
"""
import json
import sys
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from zipfile import ZipFile

D = (18634163456, 18757772823, 285658508687983644003761760)
U = 1 << 32
P, Q = 687109243, 687162097
MOD = 2**128 - 159


def pell(d, c, u, z, x, n, mod):
    """Power the quadratic unit u + sqrt(dc) from its most significant bit."""
    assert u*u == 1 + d*c
    real, imag = 1, 0
    for bit in bin(n)[2:]:
        real, imag = (real*real + d*c*imag*imag) % mod, 2*real*imag % mod
        if bit == '1':
            real, imag = (u*real + d*c*imag) % mod, (real + u*imag) % mod
    return (z*real + c*x*imag) % mod


def line(record=None):
    a, b, c = D
    r, s, t = (isqrt(x*y + 1) for x, y in ((a, b), (a, c), (b, c)))
    assert 0 < a < b and b > 4000 and 4*a*b < c < 10**86
    assert (r*r, s*s, t*t) == (a*b+1, a*c+1, b*c+1)
    assert gcd(P, Q) == 1 and P < Q < 16*U
    j0 = 6 + (-52854*pow(P, -1, Q) - 6) % Q
    k0, rem = divmod(P*j0+52854, Q)
    assert rem == 0 and (j0, k0) == (687162098, 687109244)
    if record:
        assert (tuple(record['target']), record['U'], record['p'], record['q'],
                record['modulus']) == (D, U, P, Q, MOD)
        assert abs(Q*Fraction(record['A'])-P) <= Fraction(1, 16*U)
    rows = []
    for nu, j in enumerate(range(j0, 2*U, Q)):
        k = k0 + P*nu
        m, n = j//2, k//2
        e = j % 2
        assert k % 2 == e and 0 < n < m < 2*n and m < U
        for sign in (1, -1):
            seed = 2*e + int(sign < 0)
            v = (a, c, s, sign*(t if e else 1), r if e else 1, j)
            w = (b, c, t, sign*(s if e else 1), r if e else 1, k)
            rows.append((v, w))
            if record:
                data = record['seeds'][seed]
                assert data['seed'] == seed and data['ell'] == -52854
                assert abs(Q*Fraction(data['F'])-52854) < Fraction(1, 4)
                assert [data['j0'], data['k0']] == [j0, k0]
                assert len(data['line']) == 6
                row = data['line'][nu//2]
                assert (row['nu'], row['m'], row['n']) == (nu, m, n)
                assert pell(*v, MOD) == row['V'] != row['W'] == pell(*w, MOD)
    assert len(rows) == 24
    def separates(mod):
        return all(pell(*v, mod) != pell(*w, mod) for v, w in rows)
    assert separates(MOD) and next(i for i in range(2, 18) if separates(i)) == 17
    print("24 distinct comparisons, least separating modulus 17")


def small(limit=10000):
    """Enumerate all 4-cliques directly, using no regularity assumption."""
    edges = [set() for _ in range(limit+1)]
    for y in range(2, limit+1):
        for r in range(isqrt(y)+1, y):
            x, rem = divmod(r*r-1, y)
            if rem == 0:
                edges[x].add(y)
    result = []
    for a in range(1, limit+1):
        for b in edges[a]:
            joint = edges[a] & edges[b]
            for c in joint:
                for d in joint & edges[c]:
                    rad = (a*b+1)*(a*c+1)*(b*c+1)
                    assert isqrt(rad)**2 == rad
                    assert d == a+b+c+2*a*b*c+2*isqrt(rad)
                    result.append((a, b, c, d))
    values = sorted({q[-1] for q in result})
    # OEIS A399970, Tomohiro Yamada, CC BY-SA 4.0.
    prefix = [120, 420, 528, 1008, 1520, 1680, 1980, 2080, 2380, 3432,
              3480, 4095, 5460, 5852, 6440, 6888, 7812, 8160]
    assert values[:len(prefix)] == prefix
    print("quadruples", len(result), "maxima", len(values), "through", limit)


def audit(archive):
    raw = open(archive, 'rb').read()
    assert sha256(raw).hexdigest() == 'c3f666ff0029d6821d4ac0cb358831b20315663db7ed108fce83ff2f0971b6e5'
    with ZipFile(archive) as release:
        def read(name):
            return release.read('D1-quadruples-1.0.0/certificates/' + name)
        data = read('summary.json')
        assert sha256(data).hexdigest() == '2d2a422677fb7dc78140de07cf4284268154b099672d12faa6946600057a9bdf'
        records = json.loads(data)['records']
        assert len(records) == 1984
        spans = {'E': [], 'N': []}
        counts = {}
        for name, digest in records.items():
            tag, lo, hi = name.split('_')
            spans[tag].append((int(lo), int(hi)))
            flag = name == 'N_61555264_61817408'
            block = read('resolution/original.json' if flag else 'blocks/'+name+'.json')
            assert sha256(block).hexdigest() == digest
            record = json.loads(block)
            assert record['exit'] == int(flag)
            output = record['output']
            assert sha256(output.encode()).hexdigest() == record['output_sha256']
            assert output.splitlines()[0] == f'block {tag} {lo} {hi} threads 32 modulus {MOD} U {U}'
            for row in output.splitlines():
                if row.startswith('count '):
                    _, k, v = row.split()
                    counts[k] = counts.get(k, 0) + int(v)
        for tag, size, end in [('E', 1193, 10**10), ('N', 791, 2*10**8)]:
            pos = 2
            assert len(spans[tag]) == size
            for lo, hi in sorted(spans[tag]):
                assert lo == pos < hi
                pos = hi
            assert pos == end
        assert counts['targets_tested'] == 1086404914173
        assert counts['pairs_retained'] == counts['mod_comparisons'] == 8209653045
        assert counts['UNRESOLVED'] == 1 and counts['COLLISIONS'] == 0
        print("checked all 1984 original blocks")
        return json.loads(read('resolution/resolution.json'))


if __name__ == '__main__':
    line(audit(sys.argv[1]) if len(sys.argv) > 1 else None)
    small()
