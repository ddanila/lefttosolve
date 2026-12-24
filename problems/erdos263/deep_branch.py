"""Sparse row masks for unordered siblings at depths five and six."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import lcm
from higher_branch import join, local, factors, certificate, possible, patterns
from valuation_cover import order, windows, survivor
from nonmonic import targets

CORE = (5,7,11,13,17,19,31)


class Shapes:
    def __init__(self,depth):
        self.depth = depth
        nodes = {'.','*'}
        for _ in range(depth-2):
            nodes |= {join(x,y) for x,y in product(nodes,repeat=2)}
        self.names = sorted(nodes)
        self.index = {x:i for i,x in enumerate(self.names)}
        self.parity = {x:x.count('*')%2 for x in nodes}
        self.short = {x for x in nodes if x.count('*')==1 and x.count('(')<depth-2}
        self.shallow = sum(1 << self.index[x] for x in self.short)
        self.all = self.pack(dict.fromkeys(nodes,{1}),dict.fromkeys(nodes,{1}))

    def pack(self,left,right):
        # A zero character is compatible with every local square product.
        masks = {}
        for parity,character in product((0,1),(-1,0,1)):
            masks[parity,character] = sum(1 << self.index[x] for x,cs in right.items()
                if self.parity[x]==parity and any(character*c>=0 for c in cs))
        out = {}
        for x,cs in left.items():
            value = 0
            for c in cs:
                value |= masks[1-self.parity[x],c]
            if x == '.':
                value &= ~self.shallow
            elif x in self.short:
                value &= ~(1 << self.index['.'])
            if value:
                out[self.index[x]] = value
        return out

    def decode(self,rows):
        # Cross-check the old dense enumeration at the smaller depths.
        return sum(1 << i for i,(x,y) in enumerate(patterns(self.depth))
                   if rows.get(self.index[x],0) >> self.index[y] & 1)

    def table(self,p):
        out = [{} for _ in range(p)]
        for u in range(p):
            roots = {(-t**3-u*t)%p for t in range(p)}
            for v in range(p):
                r = ((1+u)**2*(1+4*u)+27*v*v) % p
                if not r or out[r] is self.all:
                    continue
                row = (1,0,u,v)
                if v in roots and (certificate(row,[p],12) or not possible(row,p)):
                    continue
                if not (4*u**3+27*v*v)%p:
                    out[r] = self.all
                    continue
                states = {1:self.all}
                for f in factors(u,v,p):
                    more = {}
                    for a,allowed in local(u,f,p,self.depth,self.pack):
                        for b,old in states.items():
                            union(more.setdefault(a*b%p,{}),intersect(allowed,old))
                    states = more
                    if not states:
                        break
                union(out[r],states.get(r,{}))
        return out


def intersect(a,b):
    if len(a)>len(b):
        a,b = b,a
    return {i:x for i,y in a.items() if (x:=y & b.get(i,0))}


def union(a,b):
    for i,x in b.items():
        a[i] = a.get(i,0) | x


def campaign(d):
    shapes = Shapes(d)
    tables = {p:shapes.table(p) for p in CORE}
    print(d,len(shapes.names),sum(x.bit_count() for x in shapes.all.values()),flush=True)
    singles = sum(1 << i for i,x in enumerate(shapes.names) if x.count('*')==1)
    dot = shapes.index['.']
    @lru_cache(None)
    def admits(keys):
        rows = sorted((tables[p][r] for p,r in keys),key=len)
        keep = rows[0]
        for x in rows[1:]:
            keep = intersect(keep,x)
            if not keep:
                break
        # Multiple marks persist as a possible odd terminal relation at
        # any later depth. Only singleton paths require further lifting.
        for i,bits in keep.items():
            if i == dot:
                bits &= ~singles
            elif (singles >> i)&1:
                bits &= ~(1 << dot)
            if bits:
                return 2
        return int(bool(keep))

    counts = Counter()
    for a in targets():
        for base,free in windows(a):
            if not free:
                continue
            periods,rows = survivor(a,base,free)
            if not rows:
                continue
            ps = [p for p in CORE if (base*a)%p]
            steps = tuple(lcm(m,*(order(b,p) for p in ps)) for m,b in zip(periods,free))
            total = live = stable = 0
            for row in rows:
                for js in product(*(range(j,n,m) for j,n,m in zip(row,steps,periods))):
                    total += 1
                    keys = []
                    for p in ps:
                        r = base*pow(a,-4,p)
                        for b,j in zip(free,js):
                            r *= pow(b,j,p)
                        keys.append((p,r%p))
                    status = admits(tuple(keys))
                    live += status > 0
                    stable += status == 2
            if not live or a in (4,121) or len(free)>1:
                print(d,a,base,free,total,live,stable,flush=True)
            counts.update(families=1,total=total,live=live,survivors=int(bool(live)),stable=stable,protected=int(bool(stable)))
    return counts


if __name__ == '__main__':
    for d in (4,5,6):
        stats = campaign(d)
        print(stats,flush=True)
        assert stats['total']==89415 and stats['survivors']==stats['protected']==208
        assert (stats['live'],stats['stable']) == {
            4:(56386,54234),5:(56311,56250),6:(56295,56295)}[d]
    import sys
    if len(sys.argv)>1:
        from branch_cover import load, campaign as shallow
        tables = load(sys.argv[1])
        multi = sum(1 << i for i,(a,b) in enumerate(patterns(4)) if (a+b).count('*')>1)
        stable = shallow(4,{k:[x & multi for x in v] for k,v in tables.items()})
        print('multi-mark only through 97',stable)
        assert stable['survivors']==208 and stable['live']==54234
