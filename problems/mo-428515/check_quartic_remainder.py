"""Verify the finite group example realizing an exponent-eight remainder.

Gaussian coefficients are small integers represented exactly as complex numbers.
"""

from collections import defaultdict
from itertools import product
q=8
roots=(-1,1j,-1j)
def mul(p,r):
    a=defaultdict(complex)
    for (i,j),u in p.items():
        for (k,l),v in r.items():
            a[i+k,j+l]+=u*v
    for axis in (0,1):
        for d in range(max(t[axis] for t in a),2,-1):
            for t in [t for t in a if t[axis]==d]:
                v=a.pop(t)
                for k in (1,2,3):
                    w=list(t)
                    w[axis]-=k
                    a[tuple(w)]-=v
    return a
def vector(p):
    z=[p.get(t,0j) for t in product(range(3),repeat=2)]
    return [int(a.real)%q for a in z]+[int(a.imag)%q for a in z]
p={(j,i):1 for j in range(4) for i in range(j)}
polys=[p,{(j,i):v for (i,j),v in p.items()}]
for l,m in product(roots,repeat=2):
    if l*m!=1:
        p={(0,0):1}
        for z in roots:
            if z!=l:
                p=mul(p,{(1,0):1,(0,0):-z})
            if z!=m:
                p=mul(p,{(0,1):1,(0,0):-z})
        polys.append(p)
cs=[(i,j,g) for i,j in product(range(3),repeat=2) for g in (1,1j)]
cols=[vector(mul(p,{(i,j):g})) for p in polys for i,j,g in cs]

def basis(columns):
    remaining=[list(c) for c in columns]
    out=[]
    while True:
        candidates=[(v&-v,i,j) for j,c in enumerate(remaining) for i,v in enumerate(c) if v]
        if not candidates:return out
        d,i,j=min(candidates)
        c=remaining.pop(j)
        inverse=pow(c[i]//d,-1,q)
        c=[u*inverse%q for u in c]
        out.append((d,i,c))
        for k,r in enumerate(remaining):
            t=r[i]//d
            remaining[k]=[(u-t*w)%q for u,w in zip(r,c)]
def reduce_col(v,bs):
    v=list(v)
    for d,i,c in bs:
        t=v[i]//d
        if t:v=[(u-t*w)%q for u,w in zip(v,c)]
    return tuple(v)
bs=basis(cols)
def pol(v,axis):
    return {(k,0) if axis==0 else (0,k):v[k]+1j*v[k+3] for k in range(3)}
def add(a,b):return tuple((u+v)%q for u,v in zip(a,b))
def neg(a):return tuple(-u%q for u in a)
def kernels(axis,l):
    import collections
    shifted={(0,0):-l,(1,0) if axis==0 else (0,1):1}
    def form(v):return reduce_col(vector(mul(pol(v,axis),shifted)),bs)
    data=collections.defaultdict(list)
    lo=[(a,b,c,0,0,0) for a,b,c in product(range(q),repeat=3)]
    hi=[(0,0,0,a,b,c) for a,b,c in product(range(q),repeat=3)]
    for v in lo:data[form(v)].append(v)
    elts=[add(u,v) for v in hi for u in data[form(neg(v))]]
    span={(0,)*6}; gens=[]
    for v in elts:
        if v not in span:
            gens.append(v)
            span={add(u,tuple(k*t%q for t in v)) for u in span for k in range(q)}
    assert len(span)==len(elts)
    return gens
ks={(axis,l):kernels(axis,l) for axis,l in product(range(2),roots)}
extra=[]
for l,m in product(roots,repeat=2):
    if l*m!=1:
        extra += [vector(mul(pol(u,0),pol(v,1))) for u,v in product(ks[0,l],ks[1,m])]

functional = [1,4,7,0,1,4,1,6,7,6,1,2,3,6,1,0,1,0]
assert functional[0] == 1
assert all(sum(a*b for a,b in zip(functional,c)) % q == 0
           for c in cols + extra)
print("The commutator remainder has an element of order eight.")
