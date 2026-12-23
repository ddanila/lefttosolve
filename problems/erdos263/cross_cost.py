"""Finite reduced tails from a fixed origin. No floating-point decisions."""
from dataclasses import dataclass
from math import gcd, prod
from collections import Counter
from event_power import data


@dataclass(frozen=True)
class Path:
    u: tuple
    v: tuple
    b: tuple
    g: tuple

    def audit(self, m, n):
        """Return endpoint charge, aggregate hit squared, cost and hidden factor."""
        assert 0 <= m <= n <= len(self.b)
        B = G = 1
        R = 0
        xs, bs = [self.u[m]], [1]
        for j in range(m,n):
            R, B = R*self.b[j]+B, B*self.b[j]
            G *= self.g[j]
            xs.append(G*self.u[j+1])
            bs.append(B)
            assert B*self.v[m] == G*self.v[j+1]
            assert B*self.u[m] == xs[-1]+self.v[m]*R
        v = self.v[m]
        diff = self.v[n]*self.u[m]-v*self.u[n]
        assert diff >= 0 and G*diff == v*v*R
        cost = v*v//gcd(v*v,diff)
        hit = gcd(v,prod(self.u[m:n+1]))**2
        hidden = gcd(G,R)
        assert G == cost*hidden and G % hit == 0
        if max(xs) < v:
            assert xs == [a*self.u[m] % v for a in bs]
        if len(xs) >= 5:
            _,ds = data(xs)
            _,db = data([a%v for a in bs])
            for d,e in zip(ds,db):
                assert (d-self.u[m]**3*e)%v == 0
        return cost,hit,G,hidden


def follow(u,v,n,depth):
    """Continue the same reduced state to the first failed band or requested depth."""
    assert u>0 and v>0 and gcd(u,v)==1
    us,vs,bs,gs = [u],[v],[],[]
    A = 1 << (1 << n)
    for _ in range(depth):
        b = (v+u+u//2)//u
        w = b*u-v
        if not (7*A <= 8*b <= 9*A and 0 < 8*abs(w-u) <= u):
            break
        g = gcd(w,b*v)
        u,v = w//g,b*v//g
        us.append(u)
        vs.append(v)
        bs.append(b)
        gs.append(g)
        A *= A
    return Path(tuple(us),tuple(vs),tuple(bs),tuple(gs))


def scan():
    counts = Counter()
    longest = None
    for u in range(16,65):
        for off in range(-8,9):
            b = 65536+off
            for w in range(u-u//8,u+u//8+1):
                if gcd(w,u)!=1 or u==w:
                    continue
                p = follow(u,b*u-w,4,8)
                counts['starts'] += 1
                if longest is None or len(p.b)>len(longest.b):
                    longest = p
                for n in range(1,len(p.b)+1):
                    counts['depth',n] += 1
                    c,h,g,r = p.audit(0,n)
                    counts['higher' if c>h else 'lower' if c<h else 'equal'] += 1
                    if r>1:
                        counts['hidden'] += 1
                    if g==1:
                        counts['clean'] += 1
                    if n>=4:
                        scaled = [prod(p.g[:j])*p.u[j] for j in range(n+1)]
                        d = data(scaled)[1][-1]
                        counts['nonzero'] += bool(d)
                        counts['clean nonzero'] += bool(d and g==1)
    return counts,longest


if __name__ == '__main__':
    counts,best = scan()
    print(counts)
    print(best.u[0],best.v[0],best.u,best.g)
