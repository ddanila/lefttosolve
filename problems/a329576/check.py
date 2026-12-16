"""Finite checks for the block extension in README.md."""
from itertools import product

def edge(i, j):
    return j - i == 1 or (j - i == 3 and i % 3 != 0)

for i in range(-5, 18):
    assert sum(edge(j, k) for j in range(i, i+6) for k in range(j+1, i+6)) == 7

for h in (8, 9):
    free = set(range(18)) - {h}
    fixed = set(range(-5, 0)) | {h}
    pairs = [(i, j) for j in range(18) for i in range(j-5, j, 2)]
    forms = [{i, j} for i, j in pairs if edge(i, j)]
    assert len({frozenset(e & free) for e in forms}) == len(forms)
    assert all(e & free for e in forms)
    assert {tuple(sorted(e)) for e in forms if min(e)<0} == {(-1,0),(-2,1),(-1,2)}
    for a, b, c in product(range(3), repeat=3):
        val = {-1:a, -2:b, h:c}
        r = min(set(range(3)) - {-a % 3, -c % 3})
        for i in free:
            if i % 2 == 0:
                val[i] = r
        for i in free:
            if i % 2:
                val[i] = min(set(range(3)) - {-val[j] % 3 for e in forms if i in e for j in e-{i}})
        assert all((val[i]+val[j]) % 3 for i,j in forms)
    for i,j in pairs:
        if not edge(i,j):
            assert {i,j} & free
            if len({i,j} & free) == 1:
                assert ({i,j} & fixed) not in [e & fixed for e in forms if e & free == {i,j} & free]
    print(h, len(forms), "prime forms, all boundary and mod 3 checks passed")
