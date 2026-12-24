"""Odd square relations in the backwards tree, with the first norm oriented."""
from functools import lru_cache
from itertools import product


from branch_sieve import factors
from cubic_monic import possible
from cubic_sieve import certificate, primes
from valuation_cover import mul, power, sqrt_field

# A dot omits a subtree, a star marks its radicand. The parentheses
# record a square root taken before proceeding to two unordered children.
def join(a, b):
    return '.' if a == b == '.' else '('+min(a,b)+max(a,b)+')'


@lru_cache(None)
def patterns(depth):
    nodes = {'.', '*'}
    for _ in range(depth-2):
        nodes |= {join(x,y) for x,y in product(nodes,repeat=2)}
    # T is chosen with N(T)=R, so the two top children are ordered.
    # A lone mark must be at the final depth (a completed square path).
    return tuple(sorted((a,b) for a,b in product(nodes,repeat=2)
                        if (a+b).count('*') % 2 and
                        ((a+b).count('*') > 1 or (a+b).count('(') == depth-2)))


def local(u, f, p, depth, pack=None):
    def shift(j):
        a,b,c = 3*j, 3*j*j, j**3+u*j
        if len(f) == 1:
            return ((a*f[0]**2-b*f[0]+c) % p,)
        if len(f) == 2:
            return ((c-a*f[0]) % p, (b-a*f[1]) % p)
        return c % p,b % p,a % p

    def times(x,y):
        return mul(x,y,f,p)

    def combine(a,b,x,y):
        return tuple((a*i+b*j) % p for i,j in zip(x,y))

    shifts = [shift(-j) for j in range(depth+1)]
    squares = [times(x,x) for x in shifts]
    half = (p+1)//2

    def descend(j,z):
        h = combine(1,4,squares[j-1],times(shifts[j],z))
        w = sqrt_field(h,f,p)
        # 0 is retained as a possible square even at degenerate reductions.
        ans = {'.': {1}, '*': {0 if not any(h) else -1 if w is None else 1}}
        if j < depth and w is not None:
            left,right = [descend(j+1,combine(-half,k*half,shifts[j-1],w))
                          for k in (1,-1)]
            for a,x in left.items():
                for b,y in right.items():
                    ans.setdefault(join(a,b),set()).update(i*j for i in x for j in y)
        return ans

    s = tuple(-x % p for x in times(shifts[1],shift(1)))
    t = sqrt_field(s,f,p)
    if t is None:
        return []
    n = power(t,(p**len(f)-1)//(p-1),f,p)[0]
    left,right = [descend(2,tuple(i*k % p for i in t)) for k in (1,-1)]
    rows = []
    for sign, a,b in [(1,left,right),(-1,right,left)]:
        if pack is not None:
            rows.append((n*sign**len(f) % p, pack(a,b)))
            continue
        mask = 0
        for bit,(i,j) in enumerate(patterns(depth)):
            if i in a and j in b and any(x*y >= 0 for x in a[i] for y in b[j]):
                mask |= 1 << bit
        rows.append((n*sign**len(f) % p, mask))
    return rows


def full(depth):
    return (1 << len(patterns(depth)))-1


def mask(u,v,p,depth):
    r = ((1+u)**2*(1+4*u)+27*v*v) % p
    if not r or not (4*u**3+27*v*v) % p:
        return full(depth)
    states = {1:full(depth)}
    for f in factors(u,v,p):
        more = {}
        for n,bits in local(u,f,p,depth):
            for m,allowed in states.items():
                k = m*n % p
                more[k] = more.get(k,0) | (bits & allowed)
        states = more
        if not states:
            break
    return states.get(r,0)


@lru_cache(None)
def table(p,depth):
    out = [0]*p
    for u in range(p):
        roots = {(-t**3-u*t) % p for t in range(p)}
        for v in range(p):
            r = ((1+u)**2*(1+4*u)+27*v*v) % p
            if not r or out[r] == full(depth):
                continue
            row = (1,0,u,v)
            if v in roots and certificate(row,[p],12):
                continue
            bits = mask(u,v,p,depth)
            if bits & ~out[r] and (v not in roots or possible(row,p)):
                out[r] |= bits
        if all(x == full(depth) for x in out[1:]):
            break
    return out


if __name__ == '__main__':
    import json
    for depth in (3,4):
        for p in primes(97)[1:]:
            print(json.dumps([depth,p,table(p,depth)]),flush=True)
