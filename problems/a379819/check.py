import argparse
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path


@cache
def b(n):
    if not n:
        return 1
    if n % 2:
        return b(n // 2)
    half = n // 2
    low_bit = half & -half
    return b(half) + b(half - low_bit) + b(n - low_bit) + b(n // (4 * low_bit))


@cache
def coefficients(k):
    rows = [[Fraction(b((2**i - 1) * 2**j)) for j in range(k + 1)]
            for i in range(1, k + 1)]
    for j in range(k):
        pivot = next(i for i in range(j, k) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    return [row[-1] for row in rows]


def residual(n, k):
    odd = 2*n + 1
    return b(odd * 2**k) - sum(b(odd * 2**j) * r for j, r in enumerate(coefficients(k)))


@cache
def stirling(n, k):
    if not n or not k:
        return int(n == k)
    return stirling(n-1, k-1) + k*stirling(n-1, k)


@cache
def c(n, k):
    if k < 0:
        return 0
    if not n:
        return int(k == 0)
    half, odd = divmod(n, 2)
    w = n.bit_count()
    if odd:
        return c(half, k) + (w - k + 1)*c(half, k-1)
    return (w - k + 1)*c(n+1, k) + int(w-k+1 > 0)*c(half,k-1)


def check(data_path):
    data = [int(row.split()[1]) for row in data_path.read_text().splitlines()
            if row and not row.startswith('#')]
    computed = []
    for n in range(256):
        for k in range(n.bit_count()+1):
            ans = residual(n,k) / residual(2**k-1,k)
            assert ans == c(n, n.bit_count()-k), (n,k,ans)
            computed.append(ans)
    assert computed[:len(data)] == data
    for n in range(13):
        for k in range(n+1):
            scale = residual(2**k-1,k)
            assert scale == (k+1)*prod(i*i-i+1 for i in range(k+2)), (k,scale)
            assert residual(2**n-1,k) == scale*stirling(n+1,k+1)
    print(f'all {len(data)} published terms, general rows 0–255, and both diagonal claims through 12 agree')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Verify A379819 against the OEIS b-file.')
    parser.add_argument('data_path', type=Path)
    check(parser.parse_args().data_path)
