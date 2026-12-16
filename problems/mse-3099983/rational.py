"""Enumerate extensions whose square roots have denominators dividing L."""

from functools import cache
from itertools import combinations
from math import lcm

from anchors import candidates, search, square


def divisors(n):
    ds = [1]
    p = 2
    while p*p <= n:
        old = ds.copy()
        while n % p == 0:
            n //= p
            old = [p*d for d in old]
            ds.extend(old)
        p += 1 if p == 2 else 2
    if n > 1:
        ds += [n*d for d in ds]
    return ds


@cache
def labels(pair):
    x, y = sorted(pair)
    gap = y-x
    return frozenset(
        ((gap//d-d)//2)**2-x for d in divisors(gap)
        if d*d <= gap and (gap//d-d) % 2 == 0
    )


def filters(ys):
    # For each possible row residue, keep a bit mask of columns whose
    # sum with that residue is a square modulo the current modulus.
    for m in (64, 63, 55, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
        masks = [0]*m
        for i, y in enumerate(ys):
            masks[y % m] |= 1 << i
        squares = {i*i % m for i in range(m)}
        yield m, [sum(masks[(s-x) % m] for s in squares) for x in range(m)]


def scan(rows, cols, size=5):
    """Count anchors and (size-1) by size extensions. Raise on a full grid."""
    assert size in (4, 5)
    valid = four = 0
    for a in combinations(rows, 2):
        ys = sorted(labels(a))
        tests = list(filters(ys))
        memo = {}
        for b in combinations(cols, 2):
            if not labels(a).issuperset(b):
                continue
            valid += 1
            good = []
            for x in labels(b).difference(a):
                if x not in memo:
                    bits = (1 << len(ys))-1
                    for m, masks in tests:
                        bits &= masks[x % m]
                        if bits.bit_count() < size:
                            bits = 0
                            break
                    exact = set()
                    while bits:
                        y = ys[(bits & -bits).bit_length()-1]
                        bits &= bits-1
                        if square(x+y):
                            exact.add(y)
                    memo[x] = exact
                if len(memo[x]) >= size:
                    good.append(x)
            extends = False
            for i, j in combinations(good, 2):
                common = memo[i] & memo[j]
                if len(common) < size:
                    continue
                if size == 4:
                    raise ValueError((a+(i,j), sorted(common)))
                extends = True
                for k in good:
                    if k != i and k != j and len(common & memo[k]) >= 5:
                        raise ValueError((a+(i,j,k), sorted(common & memo[k])))
            four += extends
    return valid, four


def check(rows, cols):
    for side in (rows, cols):
        for pair in combinations(side, 2):
            assert labels(pair) == candidates(pair)
    for L in (1, lcm(*range(1, 11))):
        for a, b in ((rows, cols), (cols, rows)):
            result = scan([x*L*L for x in a], [y*L*L for y in b])
            if L == 1:
                assert result == search(a, b)
            print(L, result, flush=True)


if __name__ == '__main__':
    rows = [x*x-18**2 for x in (18, 282, 477, 1122)]
    cols = [y*y for y in (18, 234, 346, 514)]
    try:
        scan(rows, cols, size=4)
    except ValueError as witness:
        a, b = witness.args[0]
        assert len(set(a)) == 4 and len(set(b)) >= 4
        assert all(square(x+y) for x in a for y in b)
    else:
        raise AssertionError('failed to recover a 4 by 4 grid')
    check(rows, cols)
    check([x*x-360**2 for x in (360, 24696, 39060, 81480, 131460)],
          [y*y for y in (360, 19240, 41535, 51480, 79560, 161928)])
