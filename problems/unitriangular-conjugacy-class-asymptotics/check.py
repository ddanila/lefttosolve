#!/usr/bin/env python3
"""Independent finite checks for E. Ercan, doi:10.5281/zenodo.25773738.

No external source code, downloads or third-party packages are needed.
These tests do not establish the asymptotic estimate.
"""

from collections import Counter
from itertools import product
from math import gcd


def nu(n):
    return n * (n + 6) // 12


def coefficient(n):
    return 8 if n == 7 else n // gcd(n, 6)


def pairs(k):
    return k * (k - 1) // 2


def score(parts):
    return sum(a * b for a, b in zip(parts, parts[1:])) - sum(map(pairs, parts))


def compositions(n):
    if n == 0:
        yield ()
    for k in range(1, n + 1):
        for rest in compositions(n - k):
            yield (k,) + rest


def best(limit):
    """For every total and final part keep the best score and its multiplicity."""
    table = [{0: (0, 1)}]
    for n in range(1, limit + 1):
        row = {}
        for last in range(1, n + 1):
            values = Counter()
            for prev, (value, count) in table[n - last].items():
                values[value + prev * last - pairs(last)] += count
            top = max(values)
            row[last] = top, values[top]
        table.append(row)
        top = max(value for value, _ in row.values())
        yield n, top, sum(count for value, count in row.values() if value == top)


def gap(a, b, c):
    return (a + b + c) ** 2 + 6 * (a*a + b*b + c*c) - 12 * b * (a + c)


def check_compositions():
    # The inverse diagonal of the form in (6.2) bounds the coordinates.
    # Sylvester's criterion follows from leading minors 7, 24 and 36.
    form = ((7, -5, 1), (-5, 7, -5), (1, -5, 7))
    adj = ((24, 30, 18), (30, 48, 30), (18, 30, 24))
    for i, j in product(range(3), repeat=2):
        assert sum(form[i][k] * adj[k][j] for k in range(3)) == 36 * (i == j)
    ranges = [range(-2, 3), range(-3, 4), range(-2, 3)]
    for i, choices in enumerate(ranges):
        assert 36 * choices.stop ** 2 > 7 * adj[i][i]
    offsets = {t for t in product(*ranges) if gap(*t) <= 7}
    assert len(offsets) == 21
    for residue in range(6):
        sums = [sum(t) for t in offsets if sum(t) % 6 == residue]
        assert sum(sums) == 0 and len(sums) * gcd(residue, 6) == 6

    for n, value, count in best(100):
        assert value == nu(n)
        assert count + (n == 7) == coefficient(n)
        if n <= 16:
            winners = {p for p in compositions(n) if score(p) == value}
            assert len(winners) == count
        if n < 8:
            if n == 7:
                extra = (1, 2, 1, 2, 1)
                assert score(extra) == nu(n) - 1 and extra not in winners
            continue
        generated = set()
        for a, b, c in offsets:
            total, mod = divmod(n - a - b - c, 6)
            if mod:
                continue
            for left in range(1, total + 1):
                right = total - left
                p = (left, 2 * left + right + a, 2 * total + b, left + 2 * right + c)
                if right:
                    p += (right,)
                assert min(p) > 0 and sum(p) == n and p not in generated
                assert n * (n + 6) - 12 * score(p) == gap(a, b, c)
                assert score(p) == value
                generated.add(p)
        assert len(generated) == count
        if n <= 16:
            assert generated == winners


def partitions(total, cap):
    if not total:
        yield ()
    for part in range(min(total, cap), 0, -1):
        for rest in partitions(total - part, part):
            yield (part,) + rest


def check_degree():
    # §3. Iterate over column lengths of Jordan diagrams, including
    # types which the geometric generation condition could rule out.
    tested = 0
    for n in range(1, 37):
        bound = 0
        for columns in partitions(n, n):
            b1, r, a, u = (columns + (0,) * 4)[:4]
            t = n - b1 - r
            c = b1 - r
            C = sum(k*k for k in columns[2:])
            d = sum(k*l for k, l in zip(columns[2:], columns[4:]))
            assert (t - C) % 2 == 0
            fixed = r + (t - C)//2 + d + r*(a + u)
            top = fixed + a*c - pairs(c)
            for p in range(c+1):
                tested += 1
                value = fixed + u*(c-p) + a*p - pairs(p)
                assert value <= nu(n)
                if value == nu(n):
                    assert len(columns) <= 5
                    assert p == c or (c == 1 and a == u)
                    assert top == value
            if len(columns) <= 5:
                z = (columns + (0,)*5)[4]
                x, y, e = (r - a) - (u - z), c - z, a - u - c - z
                assert (x+2*y)**2 + 3*x*x + 3*e*e == n*(n+6) - 12*top
                if top == nu(n):
                    bound += 2 - (r == a and u == z) - (a == u and c == z == 0)
        if n >= 8:
            assert bound == coefficient(n)
    print(f"Checked {tested} partition and increase-count pairs through n=36.")


def check_series():
    # Derive the seeds in §5 from x=h-w, y=c-z and e=v-c-z. Common
    # denominator (1-s^6)(1-s^12) for the asserted series identity.
    seeds = Counter()
    for x, y, e in product(range(-1, 2), repeat=3):
        if (x + 2 * y)**2 + 3*x*x + 3*e*e > 7:
            continue
        w, z = max(-x, 0), max(-y, (-y-e+1)//2, 0)
        h, c, v = w+x, z+y, 2*z+y+e
        assert min(c, h, v) >= 0
        n = c + 2*h + 3*v + 4*w + 5*z
        seeds[n] += 2
        if x == 0:
            seeds[n] -= 1
            seeds[n+6] += 1
    for n in (0, 2, 4):
        seeds[n] -= 1
        seeds[n+12] += 1
    target = Counter()
    for j in range(1, 7):
        for shift in (0, 6):
            target[j + shift] += j // gcd(j, 6)
            target[j + shift + 6] += (6 - j) // gcd(j, 6)
    assert seeds == target


def binary_classes(n):
    """Enumerate X by changing one entry at a time, keeping columns of ad_X."""
    positions = list((i, j) for j in range(n) for i in range(j))
    pos = {p: k for k, p in enumerate(positions)}
    changes = []
    for i, j in positions:
        change = [(pos[j, k], 1 << pos[i, k]) for k in range(j + 1, n)]
        change += [(pos[k, i], 1 << pos[k, j]) for k in range(i)]
        changes.append(change)
    size = 1 << len(pos)
    cols = [0] * len(pos)
    total = size  # X = 0
    for step in range(1, size):
        for column, mask in changes[(step & -step).bit_length() - 1]:
            cols[column] ^= mask
        pivots = [0] * len(pos)
        ways = 1
        for v in cols:
            while v:
                k = v.bit_length() - 1
                if pivots[k] == 0:
                    pivots[k] = v
                    break
                v ^= pivots[k]
            else:
                ways *= 2
        total += ways
    assert total % size == 0
    return total // size


def odd_classes(n, p):
    """For each X count the solutions of XY=YX over a prime field."""
    pos = {(i, j): a for a, (i, j) in enumerate(
        (i, j) for i in range(n) for j in range(i+1, n))}
    dim = len(pos)
    total = 0
    for x in product(range(p), repeat=dim):
        pivots = {}
        for i, j in pos:
            if j == i + 1:
                continue
            row = [0] * dim
            for k in range(i+1, j):
                row[pos[k, j]] = x[pos[i, k]]
                row[pos[i, k]] = -x[pos[k, j]] % p
            for a in range(dim):
                if row[a] == 0:
                    continue
                if a not in pivots:
                    inv = pow(row[a], -1, p)
                    pivots[a] = [(v * inv) % p for v in row]
                    break
                row = [(u - row[a] * v) % p for u, v in zip(row, pivots[a])]
        total += p ** (dim - len(pivots))
    assert total % p**dim == 0
    return total // p**dim


def check_classes():
    # Pak and Soffer, arXiv:1507.00411, Appendix A, ascending powers of q-1.
    polynomials = [
        (1,), (1, 1), (1, 3, 1), (1, 6, 7, 2), (1, 10, 25, 20, 5),
        (1, 15, 65, 105, 70, 18, 1), (1, 21, 140, 385, 490, 301, 84, 8),
    ]
    for p, limit in ((2, 7), (3, 5), (5, 4), (7, 3)):
        counts = []
        for n in range(1, limit + 1):
            poly = polynomials[n-1]
            assert len(poly) - 1 == nu(n) and poly[-1] == coefficient(n)
            actual = binary_classes(n) if p == 2 else odd_classes(n, p)
            assert actual == sum(v * (p - 1)**j for j, v in enumerate(poly))
            counts.append(actual)
        print(f"q={p}", counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_degree()
    check_series()
    check_compositions()
    print("Series agrees. All compositions through 16 and maxima through 100 agree.")
    check_classes()
