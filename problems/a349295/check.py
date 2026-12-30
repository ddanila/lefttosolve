"""Cross-check the A349295 certificate from two OEIS tables and a recount."""
from fractions import Fraction
from hashlib import sha256
from itertools import product, permutations
from pathlib import Path
import re
import sys


def rows(filename, digest):
    data = Path(filename).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"{filename} differs from the checked source")
    return [tuple(map(int, line.split())) for line in data.splitlines()]


def realizable(t):
    a, b, c, d, e, f = (x*x for x in t)
    u, v, w = a+b-c, a+f-e, b+f-d
    return (4*a*b > u*u and
            4*a*b*f + u*v*w > a*w*w + b*v*v + f*u*u)


def small(fix, unlabelled, upto=7):
    # Independent check on all 117649 tuples, testing the group action
    # directly and sorting orbits. Edge order AB AC BC CD BD AD.
    edges = [(0, 1), (0, 2), (1, 2), (2, 3), (1, 3), (0, 3)]

    def edge_perm(p):
        return tuple(edges.index(tuple(sorted((p[i], p[j]))))
                     for i, j in edges)

    group = [edge_perm(p) for p in permutations(range(4))]
    reps = [edge_perm(p) for p in [(1, 0, 2, 3), (1, 0, 3, 2),
                                    (1, 2, 0, 3), (1, 2, 3, 0)]]
    orbits = [set() for _ in range(upto+1)]
    counts = [[0]*4 for _ in range(upto+1)]
    for t in product(range(1, upto+1), repeat=6):
        if not realizable(t):
            continue
        d = max(t)
        orbits[d].add(min(tuple(t[i] for i in p) for p in group))
        for k, p in enumerate(reps):
            counts[d][k] += all(t[j] == t[i] for j, i in enumerate(p))
    for n in range(1, upto+1):
        assert len(orbits[n]) == unlabelled[n]
        assert tuple(counts[n]) == fix[n-1][1:]


def verify(kurz, labelled, recount):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    t = rows(kurz, "20ff8b6de6b651581596451c28537f54063765e1426878b18cafb4502e1b9f68")
    y = rows(labelled, "729210af1496b8dfcece19fc07c998a1809a025b92dbac49e049bfbdf6f1a63a")
    z = rows(recount, "da65228e3de844d6841a5bc6c547551ed03c1e4ccd67e60eb903668c7ae0cd4d")
    assert [n for n, _ in t] == list(range(1, 1001))
    assert [n for n, _ in y] == list(range(255))
    assert [n for n, *_ in z] == list(range(1, 1001))
    small(z, dict(t))
    module = Path(__file__).with_name("Implication.lean").read_text()
    packed = int(re.search(r"def packed : ℕ := (0x[0-9a-f]+)", module)[1], 16)
    assert packed % 2**60 == 0 and packed >> (60*1001) == 0
    best, total = None, 0
    lines = []
    for (n, classes), (_, s, u, v, w) in zip(t, z, strict=True):
        h = 24*classes - 6*s - 3*u - 8*v - 6*w
        previous = total
        total += h
        assert h > 0 and total == ((packed >> (60*n)) % 2**60)
        if n <= 254:
            assert y[n] == (n, total)
        if n > 1:
            gap = n*(n-1)*(Fraction(previous, (n-1)**6) - Fraction(total, n**6))
            assert gap > 0
            best = min(best or (gap, n), (gap, n))
        lines.append(f"{n} {h} {total}\n")
    assert best == (Fraction(84904243, 550731776), 8)
    assert 10321*10**13 <= total <= 10325*10**13
    assert total == 103218229487045303
    assert sha256("".join(lines).encode()).hexdigest() == (
        "51f458a466a1f4a4eb36839733a19a471dc54d88292f2aef6c8ba391b10484fd")
    print("All 1000 cumulative counts and 999 comparisons agree. Minimum", best)


if __name__ == "__main__":
    verify(*sys.argv[1:])
