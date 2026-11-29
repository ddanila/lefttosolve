"""Finite locality certificate for the vertical depth-six strip."""
from itertools import product

from check_vertical_depth_five import rows


def restart(row):
    retained, born = row
    return retained | {p for p in born if p[0] == 0}

def block(outer, max_depth=6):
    on = {(0,q) for q in outer}
    for _ in range(2):
        on = restart(list(rows(on, 8, max_depth=max_depth))[-1])
    return list(rows(on, 8, max_depth=max_depth))

def sixth(row):
    return {q for d,q in row[1] if d == 6}

def expected(k):
    return {k+y for y in (k,k+2,k+4,k+6,-k,-k-2,-k-4,-k-6)}

if __name__ == "__main__":
    seed = list(rows({(0, 0)}, 16, max_depth=6))
    for k in (7,15):
        assert sixth(seed[k-1]) == expected(k)
    for k in (8,16):
        assert not sixth(seed[k-1])
    for bits in product((False,True),repeat=7):
        outer = {q for q,bit in zip(range(-64,33,16),bits) if bit}
        assert not sixth(block(outer)[-1]) & set(range(16)),bits
    for endpoint in range(0,257,64):
        outer = {q+offset for q in range(0,endpoint+1,64) for offset in (0,16)}
        assert sixth(block(outer)[6]) == expected(endpoint//2+31),endpoint
    print("Vertical depth-six reset and power rows verified")
