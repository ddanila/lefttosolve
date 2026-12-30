from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor


def check(m, poly):
    v = 2**m - 1
    seq = []
    a = 1
    for _ in range(v):
        seq.append(a)
        a *= 2
        if a > v:
            a ^= poly
    assert a == 1 and sorted(seq) == list(range(1, v+1))
    loc = {a: i for i,a in enumerate(seq)}
    lines = {tuple(sorted((i, j, loc[seq[i] ^ seq[j]]))) for i,j in combinations(range(v), 2)}
    assert len(lines)*6 == v*(v-1)
    bases = [L for L in lines if sum(L) % v == 0]
    assert len(bases)*6 == v-1
    pairs = Counter()
    seen = Counter()
    for B in bases*2:
        orbit = set()
        for d in range(v):
            T = tuple(sorted((i+d) % v for i in B))
            assert T in lines and reduce(xor, (seq[i] for i in T)) == 0
            pairs.update(combinations(T, 2))
            seen[T] += 1
            orbit.add(T)
        assert len(orbit) == v
    assert len(pairs) == v*(v-1)//2 and set(pairs.values()) == {2}
    assert set(seen) == lines and set(seen.values()) == {2}
    assert 2*len(bases)*3 == v-1 and reduce(xor, seq) == 0
    assert all(reduce(xor, seq[:i]+seq[i+1:]) != 0 for i in range(v))
    print(v, len(bases)*2, len(lines), len(pairs), "verified")


if __name__ == "__main__":
    for m, poly in [(3, 0b1011), (5, 0b100101), (7, 0b10000011), (9, 0b1000010001)]:
        check(m, poly)
