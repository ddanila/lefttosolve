"""Finite locality certificate for the vertical depth-five strip."""
from collections import Counter
from itertools import product

MOVES = [(dx, dy) for dx in (-2,-1,1,2) for dy in (-2,-1,1,2)
         if abs(dx) + abs(dy) == 3]

def advance(on, max_depth):
    retained = {(d+2, q+1) for d,q in on if d+2 <= max_depth}
    neighbors = Counter((d+2-dx,q+1+dy) for d,q in on for dx,dy in MOVES
                        if d+2-dx <= max_depth)
    born = {p for p,count in neighbors.items() if count == 1 and p not in retained}
    return retained, born

def rows(on, steps, max_depth=5):
    for _ in range(steps):
        retained, born = advance(on, max_depth)
        on = retained | born
        yield retained, born

def block(outer):
    retained, born = list(rows({(0,q) for q in outer},8))[-1]
    on = retained | {p for p in born if p[0] == 0}
    return list(rows(on,8))

def fifth(row):
    return {(q-1)//2 for d,q in row[1] if d == 5}

if __name__ == "__main__":
    seed_rows = list(rows({(0,0)},8))
    assert not fifth(seed_rows[-1])
    assert fifth(seed_rows[6]) == {-3,-2,-1,7,8,9}
    for bits in product((False,True),repeat=5):
        outer = {q for q,bit in zip(range(-48,32,16),bits) if bit}
        assert not {q for d,q in block(outer)[-1][1] if d==5} & set(range(16))
    for endpoint in range(0,129,32):
        k = endpoint//2+15
        assert fifth(block(set(range(0,endpoint+1,32)))[6]) == {-3,-2,-1,k,k+1,k+2}
    print("Depth-five reset and power rows verified")
