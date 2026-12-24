"""Recompute the deeper projections by brute field squares and antichains."""
from itertools import product
from math import prod
from branch_audit import field, word_ok
from deep_branch import Shapes, CORE


def brute(shapes,symbols):
    # Enumerate reachable antichains of each oriented half, identifying
    # swapped shapes only after computing the product character.
    def walk(w):
        nodes = {('.',1),('*',symbols[w])}
        if len(w)<shapes.depth-1 and w+'0' in symbols:
            for (a,x),(b,y) in product(walk(w+'0'),walk(w+'1')):
                if a!='.' or b!='.':
                    nodes.add(('('+''.join(sorted((a,b)))+')',x*y))
        return nodes
    rows = {}
    for (a,x),(b,y) in product(walk('0'),walk('1')):
        if x*y < 0:
            continue
        count = (a+b).count('*')
        if count%2 and (count>1 or (a+b).count('(')==shapes.depth-2):
            i = shapes.index[a]
            rows[i] = rows.get(i,0) | 1 << shapes.index[b]
    return rows


def verify(p):
    groups = [Shapes(d) for d in (5,6)]
    result = [[{} for _ in range(p)] for _ in groups]
    for u,v in product(range(p),repeat=2):
        r = (1+6*u+9*u*u+4*u**3+27*v*v) % p
        if not r or not word_ok(u,v,p):
            continue
        if (4*u**3+27*v*v)%p == 0:
            for dest,shapes in zip(result,groups):
                dest[r] = shapes.all.copy()
            continue
        ts = [x for x in range(p) if not (x**3+u*x+v)%p]
        fs = [(1,t) for t in ts]
        if len(ts)==1:
            fs.append((2,ts[0]))
        if not ts:
            fs.append((3,None))
        for row in product(*(field(u,v,p,*f,raw=True) for f in fs)):
            if prod(x[0] for x in row)%p != r:
                continue
            for dest,shapes in zip(result,groups):
                masks = [brute(shapes,tree) for _,tree in row]
                for i in set.intersection(*(set(m) for m in masks)):
                    z = -1
                    for m in masks:
                        z &= m[i]
                    if z:
                        dest[r][i] = dest[r].get(i,0) | z
    for dest,shapes in zip(result,groups):
        assert dest == shapes.table(p),(p,shapes.depth)


if __name__ == '__main__':
    for p in CORE:
        verify(p)
        print('deep audit',p,flush=True)
