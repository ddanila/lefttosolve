"""Finite reductions of the common elliptic quotient and backward words."""
from math import lcm
from smooth_cover import primes


def orbit(p, a=-48, b=16, G=(-4,-12)):
    # On a short model. The identity has index 0.
    u,v = (z % p for z in G)
    assert (v*v-u**3-a*u-b)%p == 0
    x,y = u,v
    rows = [None]
    while True:
        rows.append((x,y))
        if x == u and (y+v)%p == 0:
            return rows
        slope = ((3*x*x+a)*pow(2*y,-1,p) if x == u else (y-v)*pow(x-u,-1,p)) % p
        x = (slope*slope-x-u)%p
        y = (slope*(u-x)-v)%p


def forbidden(p, depth):
    # At a root both signs of s occur, one failed word is enough.
    squares = {i*i % p:i for i in range(p//2+1)}
    bad = {}
    for s in range(1,p):  # D=0 may have residue degree two
        D = s*s%p
        target = {(-1-s)%p}
        for j in range(1,depth+1):
            x,y = j*(j-s)%p,(1-j)*(1-j+s)%p
            if not x:
                break
            prev = set()
            for v in target:
                root = squares.get((y*y+4*x*v)%p)
                if root is not None:
                    prev.update(((root-y)*pow(2,-1,p)%p,(-root-y)*pow(2,-1,p)%p))
            target = prev
            if not target:
                bad[D] = min(j,bad.get(D,j))
                break
    return bad


def admissible(p,sign,P,bad):
    if P is None:
        return sign==1 or pow(p-1,(p-1)//2,p)==1
    u,y=P
    X=(1+sign*u)%p
    if not X:
        return True
    if pow(X,(p-1)//2,p)!=1:
        return False
    a,b=(16+X*X-X,4-8*X) if sign==-1 else (64+X-X*X,4*X-8)
    if a%p==0:
        return True
    r=next(i for i in range(1,p) if i*i%p==X)
    for h in (r,-r):
        t=(h*y-b)*pow(a,-1,p)%p
        if sign==1 and t*t%p==1:
            return True
        D=(1+t*t)%p if sign==-1 else pow(1-t*t,-1,p)
        if D not in bad:
            return True
    return False


def sieve(sign,depth=8,limit=1000):
    # Work in the quotient of the rank-one lattice supported at small primes.
    M=1
    left={0}
    steps=[]
    records=[]
    for p in primes(limit):
        if p in (3,7,31):
            continue
        rows=orbit(p)
        k=len(rows)
        if 18018000%k:
            continue
        bad=forbidden(p,depth)
        ok={n for n,P in enumerate(rows) if admissible(p,sign,P,bad)}
        records.append((k,p,ok))
    for k,p,ok in sorted(records):
        N=lcm(M,k)
        new={n for a in left for n in range(a,N,M) if n%k in ok}
        if len(new)*M != len(left)*N:
            steps.append((p,k,N,len(new)))
            left,M=new,N
    return M,left,steps


if __name__ == '__main__':
    for s in (-1,1):
        for depth in range(3,9):
            m,vals,steps=sieve(s,depth)
            print(s,depth,m,len(vals),sorted({n%720720 for n in vals})[:8])
        print('primes',[p for p,_,_,_ in steps])
