"""Independent integer residue sieve for labelled 12-phase polynomial words."""
from itertools import product
from math import isqrt
from smooth_cover import primes


def val(f,x):
    a,b,c=f
    return (a*x+b)*x+c


def admissible(a,B,C):
    for b,c in product(range(-B,B+1),range(-C,C+1)):
        d = b*b-4*a*c
        if d<0 or isqrt(d)**2 != d:
            yield a,b,c


def roots(f,bound):
    for p in primes(bound):
        if p>3:
            for t in range(p):
                if val(f,t)%p==0:
                    yield p,t


def triples(a,B,C,bound):
    ps = list(admissible(a,B,C))
    full = (1<<len(ps))-1
    nodes = set()
    for f in ps:
        masks = [full]*len(ps)
        for p,t in roots(f,bound):
            square = {i*i%p for i in range(1,p)}
            plus = sum(1<<j for j,r in enumerate(ps) if val(r,t+1)%p in square)
            minus = sum(1<<j for j,r in enumerate(ps)
                        if val(r,t+1)%p and val(r,t+1)%p not in square)
            for i,l in enumerate(ps):
                x = -val(l,t-1)%p
                if x:
                    masks[i] &= full ^ (minus if x in square else plus)
        for i,l in enumerate(ps):
            for j,r in enumerate(ps):
                if masks[i]>>j&1:
                    nodes.add((l,f,r))
    return nodes


def witness(fs,bound=199):
    """fs ends with the root polynomial and its right neighbour."""
    for p,t in roots(fs[-2],bound):
        states = set(range(p))
        left = t+2-len(fs)
        ys = [val(f,left+j)%p for j,f in enumerate(fs)]
        for x,y in zip(ys[:-2],ys[1:]):
            if not x:
                break
            inv = pow(x,-1,p)
            states = {z*(z+y)*inv%p for z in states}
        else:
            if -ys[-1]%p not in states:
                return p,t
    return None


def equal(f,g):
    a,b,c = g
    return (a,2*a+b,a+b+c) == f


def audit(a,B=3,C=6,bound=251):
    nodes = {(l,f,r) for l,f,r in triples(a,B,C,bound)
             if not equal(l,f) and not equal(f,r)}
    lookup = {}
    for l,f,r in nodes:
        lookup.setdefault((l,f),set()).add(r)
    edges = {}
    for f in admissible(a,B,C):
        checks = []
        for p,t in roots(f,bound):
            square = {i*i%p:i for i in range(p)}
            checks.append((p,t,square))
        for k,l,mid in nodes:
            if mid!=f:
                continue
            rs = set(lookup.get((l,f),()))
            for p,t,square in checks:
                if not rs:
                    break
                x,y = val(k,t-2)%p,val(l,t-1)%p
                if x*y==0:
                    continue
                def accepts(r):
                    z = square.get(-y*val(r,t+1)%p)
                    return z is not None and ((y*y+4*x*z)%p in square or
                                              (y*y-4*x*z)%p in square)
                rs = {r for r in rs if accepts(r)}
            edges[k,l,f] = [(l,f,r) for r in rs]
    # Discard vertices without incoming or outgoing edges until stable.
    while True:
        keep = {v for v in edges if edges[v]} & {w for vs in edges.values() for w in vs}
        if len(keep)==len(edges):
            break
        edges = {v:[w for w in edges[v] if w in keep] for v in keep}
    return len(nodes),edges


def walks(edges):
    def extend(path):
        if len(path)==12:
            if path[0] in edges[path[-1]]:
                yield tuple(v[1] for v in path)
            return
        for w in edges[path[-1]]:
            yield from extend(path+[w])
    for start in sorted(edges):
        yield from extend([start])


def reject(word):
    for depth in range(1,13):
        for i in range(12):
            fs = tuple(word[j%12] for j in range(i-depth,i+2))
            w = witness(fs)
            if w:
                return i,depth,*w
    return None


if __name__ == '__main__':
    for a in range(1,9):
        n,g = audit(a)
        print(a,n,len(g),sum(map(len,g.values())))
        assert len(g) <= 100
        for word in walks(g):
            result = reject(word)
            assert result is not None
            print(word[:2],result)
