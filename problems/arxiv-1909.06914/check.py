"""Exact finite checks for the one-neighbor case of Gravner and Liu."""
from collections import Counter
from itertools import product, permutations
from math import lcm, prod, perm


def decomposition(f):
    """Classify a letter by its cycle, or drop it if it is transient."""
    cycles = set()
    for i in range(len(f)):
        j = i
        for t in range(1, len(f) + 1):
            j = f[j]
            if j == i:
                j = i
                least = i
                for _ in range(t):
                    j = f[j]
                    least = min(least, j)
                cycles.add((least, t))
                break
    return tuple(sorted(cycles))


def law_on_words(f, s):
    periodic = {}
    for a in range(len(f)):
        b = a
        for t in range(1, len(f) + 1):
            b = f[b]
            if b == a:
                periodic[a] = t
                break
    primitive, admissible = set(), set()
    for w in product(periodic, repeat=s):
        t = lcm(*(periodic[a] for a in w))
        if s == 1 or len(set(w)) > 1:
            admissible.add(t)
        if all(w != w[i:] + w[:i] for i in range(1, s)):
            primitive.add(t)
    assert primitive == admissible
    return max(primitive, default=0)


def moments(n):
    ordered = Counter()
    laws = {s: Counter() for s in range(1, 6)}
    for f in product(range(n), repeat=n):
        cycles = decomposition(f)
        for j in range(len(cycles) + 1):
            for seq in permutations(cycles, j):
                ordered[tuple(t for _, t in seq)] += 1
        if n <= 4:
            for s, hist in laws.items():
                hist[law_on_words(f, s)] += 1
    # Positive compositions of totals 0 through n, including the empty list.
    assert len(ordered) == 2**n
    for lengths, count in ordered.items():
        total = sum(lengths)
        assert count * prod(lengths) == perm(n, total) * n**(n - total)
    for s, hist in laws.items():
        if n <= 4:
            assert sum(hist.values()) == n**n
            assert hist[0] == (n**(n-1) if s > 1 else 0)
    return laws


def verify():
    laws = {n: moments(n) for n in range(1, 7)}
    assert laws[2][1] == {1: 3, 2: 1}
    assert laws[3][3] == {0: 9, 1: 7, 2: 9, 3: 2}
    assert laws[4][3] == {0: 64, 1: 61, 2: 93, 3: 32, 4: 6}
    # Two distinct cycles may share a factor and still give the optimum.
    f = tuple(range(1, 6)) + (0,) + tuple(range(7, 16)) + (6,)
    assert law_on_words(f, 2) == 30
    print("All 126 ordered length lists and 20 period histograms verified.")


if __name__ == "__main__":
    verify()
