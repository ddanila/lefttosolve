"""Exact cyclic sieve for Y_n proportional to A n^2+B_r n+C_r, r=n mod 12."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt


def root(x):
    if x < 0:
        return None
    r = Q(isqrt(x.numerator), isqrt(x.denominator))
    return r if r*r == x else None


def mul(x,y,d):
    a,b = x
    c,e = y
    return a*c+d*b*e, a*e+b*c


def scale(k,x):
    return k*x[0], k*x[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def sqrt_field(x,d):
    a,b = x
    if not b:
        u = root(a)
        if u is not None:
            return u,Q(0)
        v = root(Q(a,d))
        return None if v is None else (Q(0),v)
    t = root(a*a-d*b*b)
    if t is not None:
        for s in (t,-t):
            u = root(Q(a+s,2))
            if u:
                return u,b/(2*u)
    return None


def disc(p):
    a,b,c = p
    return b*b-4*a*c


@cache
def at(p,q,j):
    """q(alpha+j), where p(alpha)=0 and alpha=(-b+sqrt(d))/(2a)."""
    a,b,c = p
    A,B,C = q
    assert a == A
    h = 2*a*j+B-b
    return a*j*j+B*j+C-c-Q(h*b,2*a), Q(h,2*a)


@cache
def first(l,p,r):
    d = disc(p)
    u,v = at(p,l,-1),at(p,r,1)
    if u==(0,0) or v==(0,0):
        return None
    return sqrt_field(scale(-1,mul(u,v,d)),d)


def second(k,l,p,r):
    t = first(l,p,r)
    if t is None:
        return False
    d = disc(p)
    a,b = at(p,k,-2),at(p,l,-1)
    w = mul(b,b,d)
    return any(sqrt_field(add(w,scale(s,mul(a,t,d))),d) is not None for s in (4,-4))


def norm_key(x,d):
    a,b = x
    n = a*a-d*b*b
    return n.numerator*n.denominator


def graph(A,B,C):
    ps = [(A,b,c) for b in range(-B,B+1) for c in range(-C,C+1)
          if root(disc((A,b,c))) is None]
    nodes = []
    for p in ps:
        left = [(q,norm_key(at(p,q,-1),disc(p))) for q in ps]
        right = [(q,norm_key(at(p,q,1),disc(p))) for q in ps]
        for l,u in left:
            for r,v in right:
                n = u*v
                if n>0 and isqrt(n)**2==n and first(l,p,r) is not None:
                    nodes.append((l,p,r))
    nxt = {}
    for l,p,r in nodes:
        nxt.setdefault((l,p),[]).append(r)
    edges = {node:[(l,p,r) for r in nxt.get((l,p),[]) if second(k,l,p,r)]
             for node in nodes for k,l,p in [node]}
    return ps,edges


def closed(edges,n=12):
    """Counts labelled closed walks, including smaller periods."""
    total = 0
    active = set()
    for start in edges:
        counts = {start:1}
        for _ in range(n):
            new = {}
            for v,w in counts.items():
                for t in edges[v]:
                    new[t] = new.get(t,0)+w
            counts = new
            if not counts:
                break
        if start in counts:
            active.add(start)
            total += counts[start]
    return total,active


def run(A,B,C):
    ps,edges = graph(A,B,C)
    count,active = closed(edges)
    print(A,B,C,len(ps),len(edges),sum(map(len,edges.values())),count,len(active))
    print('examples',sorted(active)[:4])
    at.cache_clear()
    first.cache_clear()


if __name__ == '__main__':
    for a in range(1,9):
        run(a,3,6)
