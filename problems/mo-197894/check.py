"""An independent check of the permutation totals in the MO 197894 manuscript.

Use the adjacent-minor identity for the Bessel Toeplitz determinants.
Inputs are a maximum size (default 513) and optionally the author's sums.txt.
All coefficients and counts are integers. No external packages are required.
"""

from hashlib import sha256
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import sys


def distributions(limit):
    """C[l][n] counts permutations of n with LIS length at most l."""
    # D_l(z) = sum C[l][n] z^n / (n!)^2, D_0 = 1.
    # D_(l+1) D_(l-1) = D_l (z D_l')' - z (D_l')^2.
    # Pair terms i,j with i+j=n+1 in the RHS. The diagonal is zero.
    C = [[1] + [0] * limit for _ in range(limit + 2)]
    for n in range(limit):
        binoms = [comb(n, i) for i in range(n + 1)]
        squares = [a*a for a in binoms]
        diff = [(binoms[i]-binoms[i-1])**2 for i in range(1, n//2 + 1)]
        for l in range(1, n+1):
            a, b, c = C[l-1], C[l], C[l+1]
            v = sum(w*c[i]*a[n-i] for i, w in enumerate(squares))
            v -= sum(w*b[i]*b[n+1-i] for i, w in enumerate(diff, 1))
            assert 0 <= v <= factorial(n+1)
            assert v >= a[n+1]
            b[n+1] = v
        v = factorial(n+1)
        for l in range(n+1, limit+2):
            C[l][n+1] = v
        assert C[1][n+1] == 1
        assert C[2][n+1] == comb(2*n+2, n+1)//(n+2)
    return C


def shape_counts(C, limit):
    """Insert a box at a time. Pairs of tableaux have equal shapes."""
    shapes = {(): 1}
    for n in range(limit+1):
        mass = [0]*(n+1)
        for shape, count in shapes.items():
            mass[shape[0] if shape else 0] += count*count
        assert sum(mass) == factorial(n)
        total = 0
        for l, value in enumerate(mass):
            total += value
            assert total == C[l][n]
        if n == limit:
            break
        next_shapes = {}
        for shape, count in shapes.items():
            for i, length in enumerate(shape+(0,)):
                if i == 0 or shape[i-1] > length:
                    key = shape[:i]+(length+1,)+shape[i+1:]
                    next_shapes[key] = next_shapes.get(key, 0) + count
        shapes = next_shapes


def enumeration(C, limit):
    """Dynamic programming on the increasing subsequence's final index."""
    for n in range(limit+1):
        mass = [0]*(n+1)
        for perm in permutations(range(n)):
            lengths = []
            for j, x in enumerate(perm):
                lengths.append(1+max((v for i, v in enumerate(lengths)
                                      if perm[i] < x), default=0))
            mass[max(lengths, default=0)] += 1
        assert all(sum(mass[:l+1]) == C[l][n] for l in range(n+1))


def main(limit=513, comparison=None):
    assert 1 <= limit <= 513
    C = distributions(limit)
    shape_counts(C, min(limit, 32))
    enumeration(C, min(limit, 8))
    numerators = [sum(factorial(n)-C[l][n] for l in range(n))
                  for n in range(limit+1)]
    contents = ''.join(f'{n} {x}\n' for n, x in enumerate(numerators)).encode()
    digest = sha256(contents).hexdigest()
    if comparison:
        assert contents == Path(comparison).read_bytes()
    if limit == 513:
        assert digest == '67828dd369d5203581cba0a7762d450d571d7a1d6ee78a6bd324edc33ba1a60b'
    print(f'Checked all distributions through {limit}, shapes through {min(limit, 32)}, '
          f'permutations through {min(limit, 8)}')
    print(f'{len(numerators)} exact mean numerators, SHA-256 {digest}')


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 513,
         sys.argv[2] if len(sys.argv)>2 else None)
