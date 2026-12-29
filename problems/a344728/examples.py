"""Independent finite checks for the type D count and Leshner's local witnesses."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import re


def require(ok, where):
    if not ok:
        raise ValueError(where)


def roots(n):
    return [(i, j, s) for i, j in combinations(range(n), 2) for s in (-1, 1)]


def positions(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def matrix(o):
    """The matrix D from the public statement."""
    n = len(o)
    isolated = n - 1 if o[-2] == o[-1] else n - 2
    sign = [1 - 2 * a for a in o]
    sign[-2] = sign[-1]

    def entry(i, j):
        if i == j:
            return 1
        if isolated in (i, j):
            return 0
        return sign[i] if j < i else -sign[j]

    return [[entry(i, j) for j in range(n)] for i in range(n)]


def euler(D, x, y):
    i, j, s = x
    a, b, t = y
    return D[i][a] + t * D[i][b] + s * (D[j][a] + t * D[j][b])


def simple(n, x):
    """Express e_i + s e_j in simple roots, with the two fork coordinates last."""
    i, j, s = x
    right = (s + 1) // 2
    left = right - s * (j == n - 1)
    return [int(i <= k) + s * (j <= k) for k in range(n - 2)] + [left, right]


def graph(o, x, y):
    f = len(o) - 2
    total = sum(a * b for a, b in zip(x, y))
    for j in range(1, len(o)):
        i = min(j, f) - 1
        total -= x[j] * y[i] if o[j] else x[i] * y[j]
    return total


def tilts(o):
    n = len(o)
    D = matrix(o)
    positive = roots(n)
    vectors = [simple(n, x) for x in positive]
    gen = []
    for i, x in enumerate(positive):
        mask = 0
        for j, y in enumerate(positive):
            a = euler(D, x, y)
            require(a == 2 * graph(o, vectors[i], vectors[j]), (o, x, y))
            if a >= 0:
                mask |= 1 << j
        gen.append(mask)
    adj = [sum(1 << j for j in positions(row) if gen[j] >> i & 1) for i, row in enumerate(gen)]

    def extend(candidates, generated, remaining):
        if remaining == 0:
            yield generated
            return
        while candidates.bit_count() >= remaining:
            bit = candidates & -candidates
            i = bit.bit_length() - 1
            candidates -= bit
            yield from extend(candidates & adj[i], generated & gen[i], remaining - 1)

    universe = (1 << len(gen)) - 1
    classes = list(extend(universe, universe, n))
    require(len(classes) == len(set(classes)), "two tilts have the same generated class")
    return classes


def intervals(classes):
    """Count all ordered endpoints for which the closed interval has no incomparable pair."""
    by_root = {}
    for j, row in enumerate(classes):
        for k in positions(row):
            by_root[k] = by_root.get(k, 0) | 1 << j
    all_tilts = (1 << len(classes)) - 1
    up, down = [], []
    for row in classes:
        greater = smaller = all_tilts
        for k, members in by_root.items():
            if row >> k & 1:
                greater &= members
            else:
                smaller &= ~members
        up.append(greater)
        down.append(smaller)
    comparable = [u | d for u, d in zip(up, down)]
    total = 0
    for greater in up:
        for j in positions(greater):
            segment = greater & down[j]
            total += all((segment & ~comparable[i]) == 0 for i in positions(segment))
    return total


def formula(n):
    return comb(2 * n - 2, n - 1) * (
        Fraction(9 * n, 4) - Fraction(51, 8) - Fraction(5, 16 * n - 24)
        + Fraction(1, n) + Fraction(6, n + 1)
    )


def polynomial(f, count):
    right = comb(2 * f + 2, f + 1) * f * (9 * f**3 + 42 * f**2 + 62 * f + 31)
    return 2 * (2 * f + 1) * (f + 2) * (f + 3) * count == right


def check_terms(text):
    """Compare the OEIS table with both exact formulas, without assuming the count theorem."""
    rows = [tuple(map(int, line.split())) for line in text.splitlines()
            if line.strip() and not line.startswith("#")]
    require([n for n, _ in rows] == list(range(3, 1660)), "incomplete b-file")
    for n, val in rows:
        require(val == formula(n) and polynomial(n - 2, val), f"mismatch at rank {n}")
    print(len(rows), "published terms match both formulas, ranks 3 to 1659")


def inspect_ranks(top):
    for n in range(3, top + 1):
        f = n - 2
        expected = formula(n)
        # o(0) cancels from the form, but include both settings as a separate check.
        for o in product((False, True), repeat=n):
            classes = tilts(o)
            count = intervals(classes)
            require(count == expected, (o, count, expected))
            require(polynomial(f, count), (o, count))
        print(f"D{n}   {2**n} masks   {len(classes)} tilts   {count} linear intervals")


def code(n, x):
    i, j, s = x
    return 2 * (n * i + j) + int(s > 0)


def decode(n, c):
    return (c // (2 * n), (c // 2) % n, 1 if c & 1 else -1)


def covered_pairs(r):
    n = r + 2
    for x, y in product(roots(n), repeat=2):
        if set(range(r)) <= {*x[:2], *y[:2]}:
            yield r, code(n, x), code(n, y)


def placement(r, x):
    def at(i):
        return 5 * min(r, i) + 4 + max(i - r, 0)

    return at(x[0]), at(x[1]), x[2]


def synthetic(r, mask):
    row = []
    for i in range(5 * r + 6):
        if i >= 5 * r + 4:
            row.append(mask >> (r + i - (5 * r + 4)) & 1)
        elif i % 5 == 4:
            row.append(mask >> (i // 5) & 1)
        else:
            row.append(i % 5 % 2)
    return row


def verify_row(r, cx, cy, packed, mask, D, comparisons):
    n = r + 2
    x, y = decode(n, cx), decode(n, cy)
    a, b = placement(r, x), placement(r, y)
    if euler(D, a, b) <= 0:
        return "vacuous"
    key = r, cx, cy, mask
    word = packed >> (21 * mask)
    mid, first, second = [decode(n, word >> shift & 127) for shift in (0, 7, 14)]
    negative = x[2] == y[2] == -1

    def lift(z):
        require(z[0] < z[1] < n and not (negative and z[2] == 1), key)
        return placement(r, z)

    middle = lift(mid)
    out_a, in_b = comparisons(a)[0], comparisons(b)[1]
    out_m, in_m = comparisons(middle)
    require(not (out_m & ~out_a or in_m & ~in_b), key)
    if euler(D, b, a) >= 0:
        # The small endpoint is lexicographically least as a signed root vector.
        def vector(z):
            return tuple(int(i == z[0]) + z[2] * (i == z[1]) for i in range(n))

        require(mid == min(x, y, key=vector), key)
        return "compatible"
    p, q = lift(first), lift(second)
    require(euler(D, p, q) <= 0 and euler(D, q, p) <= 0, key)
    out_p, in_p = comparisons(p)
    out_q, in_q = comparisons(q)
    require(not ((out_p | out_q) & ~(out_a | comparisons(b)[0])), key)
    require(not ((in_p | in_q) & ~(comparisons(a)[1] | in_b)), key)
    return "incompatible"


def check_table(text):
    """Reconstruct the witnesses directly using the public matrix, including zero words."""
    words = {}
    for a, b, c, val in re.findall(r"^  \| (\d+), (\d+), (\d+) => (\d+)$", text, re.M):
        key = int(a), int(b), int(c)
        require(key not in words, "duplicate table entry")
        words[key] = int(val)
    require("  | _, _, _ => 0" in text, "missing default word")
    keys = [tuple(map(int, row)) for row in re.findall(r"^  \((\d+),(\d+),(\d+)\)", text, re.M)]
    all_pairs = [pair for r in range(5) for pair in covered_pairs(r)]
    require(len(keys) == len(all_pairs) == 208 and set(keys) == set(all_pairs), "pair coverage")
    require(len(words) == 170 and words.keys() <= set(keys), "word coverage")
    counts = Counter()
    for r in range(5):
        pairs = list(covered_pairs(r))
        # Checking every positive root is stronger than restricting its two endpoints.
        tests = roots(5 * r + 6)
        for mask in range(1 << (r + 2)):
            D = matrix(synthetic(r, mask))
            cache = {}

            def comparisons(x):
                if x not in cache:
                    outgoing = incoming = 0
                    for j, z in enumerate(tests):
                        outgoing |= (euler(D, x, z) > 0) << j
                        incoming |= (euler(D, z, x) > 0) << j
                    cache[x] = outgoing, incoming
                return cache[x]

            for key in pairs:
                result = verify_row(*key, words.get(key, 0), mask, D, comparisons)
                counts[result] += 1
    require(sum(counts.values()) == 5328, counts)
    print("208 directed pairs   170 explicit words   38 default words", dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("--rank", type=int, default=6, choices=range(3, 8))
    parser.add_argument("--terms", type=Path, help="OEIS b344728.txt through rank 1659")
    args = parser.parse_args()
    if args.terms:
        check_terms(args.terms.read_text())
    check_table(args.table.read_text())
    inspect_ranks(args.rank)
