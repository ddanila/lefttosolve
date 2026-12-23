"""Independent checks of the numeric tables in QuotientProof.md, Python stdlib only."""
from fractions import Fraction as Q
from functools import cache
from math import lcm, isqrt
from pathlib import Path
import re

E = (0,-48,16)
B = (45,-93,-961)
C = (-45,-189,3969)


def f(F,x):
    a,b,c = F
    return ((x+a)*x+b)*x+c


def add(F,P,R,p=None):
    if P is None or R is None:
        return P if R is None else R
    a,b,_ = F
    x,y = P
    u,v = R
    if x == u:
        if not y or v != y:
            return None
        n,d = 3*x*x+2*a*x+b,2*y
    else:
        n,d = v-y,u-x
    s = n*pow(d,-1,p)%p if p else Q(n,d)
    z = s*s-x-u-a
    w = s*(x-z)-y
    return (z%p,w%p) if p else (z,w)


def mul(F,P,k,p=None):
    out = None
    while k:
        if k&1:
            out = add(F,out,P,p)
        P = add(F,P,P,p)
        k //= 2
    return out


def cardinal(F,p):
    return 1+sum(1 if not f(F,x)%p else 2 if pow(f(F,x),(p-1)//2,p)==1 else 0
                 for x in range(p))


def numerator(F,P,p,m):
    """x numerator for [m], via division polynomials at a point modulo p^2."""
    a,b,c = F
    x,y = P
    M = p*p
    b2,b4,b6,b8 = 4*a,2*b,4*c,4*a*c-b*b

    @cache
    def psi(j):
        if j==0:
            return 0
        if j==1:
            return 1
        if j==2:
            return 2*y%M
        if j==3:
            return (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)%M
        if j==4:
            return (2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+
                         10*b8*x*x+(b2*b8-b4*b6)*x+b4*b8-b6*b6))%M
        k = j//2
        if j%2:
            return (psi(k+2)*psi(k)**3-psi(k-1)*psi(k+1)**3)%M
        return (psi(k)*pow(2*y,-1,M)*(psi(k+2)*psi(k-1)**2-
                                      psi(k-2)*psi(k+1)**2))%M
    return (x*psi(m)**2-psi(m+1)*psi(m-1))%M


def jet(F,P,p):
    x,y = P
    assert y*y == f(F,x)
    a,b,_ = F
    m = cardinal(F,p)
    N = lcm(m,6)
    # A third auxiliary multiplier, distinct from both GP runs.
    N *= 5
    U = mul(F,P,N)
    M = p*p
    L = H = 0
    if U is not None:
        u,v = U
        z = -u/v/N
        L = z.numerator*pow(z.denominator,-1,M)%M
        assert L%p == 0
        L //= p
        assert L
        unit = ((u+a//3)/4).numerator
        H = -(pow(unit,p-1,M)//p)*pow(N*N,-1,p)%p
    else:
        assert mul(F,P,3) is None
    xp = x+p
    yp = y+p*((3*x*x+2*a*x+b)*pow(2*y,-1,p)%p)
    assert (yp**2-f(F,xp))%M == 0
    A = numerator(F,P,p,m)
    delta = (numerator(F,(xp,yp),p,m)-A)%M
    assert delta%p == 0
    slope = (delta//p)*pow(m*m*A,-1,p)%p
    return L,H,slope,(slope-(H*pow(L*y,-1,p) if L else 0))%p


def heights():
    rows = [(E,(0,4),13),(B,(-31,-124),13),(E,(0,4),11),(C,(63,252),11),
            (E,(8,12),11),(C,(7,28),11),(C,(0,63),11)]
    got = [jet(*r) for r in rows]
    assert got == [(11,7,3,12),(3,0,4,4),(9,7,10,4),(0,0,7,7),
                   (6,8,6,1),(1,10,10,1),(10,10,2,6)]
    for sign,r,d,p,j in [(-1,1,-31,13,0),(1,1,63,11,2),(1,3,63,11,4)]:
        s = 2*sign*r*got[j][-1]+2*d*pow(r**3,-1,p)*got[j+1][-1]-2*pow(r,-1,p)
        assert s%p == {0:12,2:8,4:10}[j]
    return got


def survivors(sign):
    """Strike classes directly from a full bit vector using only Lean's masks."""
    src = Path(__file__).with_name('QuotientWords.lean').read_text()
    masks = {int(p):int(m,16) for p,m in re.findall(r'def mask(\d+) : ℕ := (0x[0-9a-f]+)',src)}
    assert len(masks)==14 and sum(x.bit_count() for x in masks.values())==34
    M = 18018000
    left = bytearray([1])*M
    for p in range(5,1001,2):
        if p in (7,31) or any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        G = (-4%p,-12%p)
        if mul(E,G,M,p) is not None:
            continue
        size = cardinal(E,p)
        assert size < 1200
        k = next(i for i in range(1,size+1) if size%i==0 and mul(E,G,i,p) is None)
        assert M%k == 0
        # Enumerate feasible images from r itself, including both y signs.
        ok = set()
        if sign == 1 or p%4 == 1:
            ok.add(None)
        roots = {y*y%p:y for y in range(p)}
        for r in range(p):
            X = r*r%p
            x = sign*(X-1)%p
            y0 = roots.get(f(E,x)%p)
            if y0 is None:
                continue
            a,b = (16+X*X-X,4-8*X) if sign<0 else (64+X-X*X,4*X-8)
            for y in (y0,-y0%p):
                if r and a%p:
                    t = (r*y-b)*pow(a,-1,p)%p
                    if sign<0 or (1-t*t)%p:
                        D = (1+t*t)%p if sign<0 else pow(1-t*t,-1,p)
                        if D and (masks.get(p,0)>>((1-D)%p))&1:
                            continue
                ok.add((x,y))
        for i in range(k):
            if mul(E,G,i,p) not in ok:
                left[i::k] = bytes(M//k)
    out = []
    i = left.find(1)
    while i>=0:
        out.append(i)
        i = left.find(1,i+1)
    return out




def factors(n):
    out = set()
    for p in range(2,isqrt(n)+1):
        while n%p == 0:
            out.add(p)
            n //= p
    if n > 1:
        out.add(n)
    return out


def saturation():
    """For all primes needed for the index, prove nondivisibility by reduction."""
    # Formal quotients at the bad places and the two working primes.
    needed = {2,3,5,7,11,13,31} | factors(cardinal(E,31))
    witnesses = {}
    M = 18018000
    for p in range(5,5001,2):
        if p==7 or factors(p)!={p}:
            continue
        G = (-4%p,-12%p)
        size = cardinal(E,p)
        if p<1000 and p!=31 and mul(E,G,M,p) is None:
            needed.update(factors(size))
        for q in factors(size):
            if mul(E,G,size//q,p) is not None:
                witnesses.setdefault(q,p)
        if p>1000 and needed.issubset(witnesses):
            break
    assert needed.issubset(witnesses), needed-set(witnesses)
    return {q:witnesses[q] for q in sorted(needed)}

if __name__ == '__main__':
    print(heights())
    print(saturation())
    for s in (-1,1):
        print(s,survivors(s))
