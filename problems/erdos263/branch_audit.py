"""Small-prime audit using brute square tables and labelled terminal sets."""
from functools import lru_cache
from itertools import product
from math import prod

# Only the final serialization uses the same canonical bit order.
from higher_branch import patterns


def word_ok(u,v,p):
    def f(j):
        return (j**3+u*j+v) % p
    if all(f(j) for j in range(p)):
        return True
    states = set(range(1,p))
    for j in range(p*p):
        a,b,c = f(j),f(j+1),f(j+2)
        if b:
            inv = pow(b,-1,p)
            states = {((a*i*i+c)*inv-i) % p for i in states}-{0}
        elif any(not (a*i*i+c) % p for i in states):
            states = set(range(1,p))
        else:
            return False
        if not states:
            return False
    return True


def labels(leaves, k):
    here = [w[1:] for w in leaves if w[0] == k]
    if not here:
        return '.'
    if '' in here:
        assert len(here) == 1
        return '*'
    return '('+''.join(sorted(labels(here,j) for j in '01'))+')'


@lru_cache(maxsize=12)
def roots(p,u,v,t):
    # Evaluate each element's square directly. Use three coordinates
    # throughout, including for the proper factors.
    if t is None:
        return {((a*a-2*b*c*v) % p, (2*a*b-2*b*c*u-c*c*v) % p,
                 (b*b+2*a*c-u*c*c) % p): (a,b,c)
                for a,b,c in product(range(p),repeat=3)}
    if t == 'linear':
        return {(a*a % p,0,0):(a,0,0) for a in range(p)}
    return {((a*a-(t*t+u)*b*b) % p,(2*a*b-t*b*b) % p,0):(a,b,0)
            for a,b in product(range(p),repeat=2)}


def field(u,v,p,degree,t,*,raw=False):
    sq = roots(p,u,v,'linear' if degree == 1 else t)
    def reduce(a,b,c):
        if degree == 1:
            return ((a+b*t+c*t*t) % p,0,0)
        if degree == 2:
            return ((a-c*(t*t+u)) % p,(b-c*t) % p,0)
        return a%p,b%p,c%p
    def times(x,y):
        a,b,c = x
        d,e,f = y
        return reduce(a*d-(b*f+c*e)*v,a*e+b*d-u*(b*f+c*e)-c*f*v,
                      a*f+b*e+c*d-c*f*u)
    def norm(x):
        a,b,c = x
        if degree == 1:
            return a
        if degree == 2:
            return (a*a-a*b*t+b*b*(t*t+u)) % p
        d,e,f = times(x,(0,1,0))
        g,h,i = times(x,(0,0,1))
        return (a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)) % p

    def shift(j):
        return reduce(j**3+j*u,3*j*j,3*j)

    def visit(path,z):
        j = -len(path)-1
        b,c = shift(j),shift(j+1)
        h = tuple((x+4*y)%p for x,y in zip(times(c,c),times(b,z)))
        for depth in choices:
            if -j <= depth:
                choices[depth][path] = 0 if not any(h) else 1 if h in sq else -1
        if h in sq and j > -max(choices):
            for index,sign in enumerate((1,-1)):
                w = tuple((sign*x-y)*((p+1)//2)%p for x,y in zip(sq[h],c))
                visit(path+str(index),w)

    s = tuple(-x % p for x in times(shift(-1),shift(1)))
    if s not in sq:
        return []
    ans = []
    for sign in (-1,1):
        z = tuple(sign*x % p for x in sq[s])
        choices = {6:{}} if raw else {3:{},4:{}}
        visit('0',z)
        visit('1',tuple(-x % p for x in z))
        if raw:
            ans.append((norm(z),choices[6]))
            continue
        bits = []
        for d in (3,4):
            symbols = choices[d]
            ok = 0
            for leaves,i in subsets(d):
                if all(w in symbols for w in leaves) and prod(symbols[w] for w in leaves) >= 0:
                    ok |= 1 << i
            bits.append(ok)
        ans.append((norm(z),*bits))
    return ans


@lru_cache(None)
def subsets(d):
    # Enumerate prefix-free sets directly on a full binary tree.
    def lists(w):
        yield ()
        yield (w,)
        if len(w) < d-1:
            for x,y in product(lists(w+'0'),lists(w+'1')):
                if x or y:
                    yield x+y
    out = []
    for a,b in product(lists('0'),lists('1')):
        leaves = a+b
        if len(leaves) % 2 and (len(leaves)>1 or len(leaves[0]) == d-1):
            code = labels(leaves,'0'),labels(leaves,'1')
            out.append((leaves,patterns(d).index(code)))
    assert {i for _,i in out} == set(range(len(patterns(d))))
    return out


def audit(p,only=None):
    out = [[0]*p for _ in (3,4)]
    for u,v in product(range(p),repeat=2):
        r = (1+6*u+9*u*u+4*u**3+27*v*v) % p
        if not r or (only is not None and r != only) or not word_ok(u,v,p):
            continue
        if (4*u**3+27*v*v) % p == 0:
            for i in range(2):
                out[i][r] = (1 << len(patterns(3+i)))-1
            continue
        ts = [t for t in range(p) if (t**3+u*t+v) % p == 0]
        fs = [(1,t) for t in ts]
        if len(ts) == 1:
            fs.append((2,ts[0]))
        if not ts:
            fs.append((3,None))
        for row in product(*(field(u,v,p,*f) for f in fs)):
            if prod(x[0] for x in row) % p == r:
                for i in range(2):
                    keep = -1
                    for x in row:
                        keep &= x[i+1]
                    out[i][r] |= keep
    return out


if __name__ == '__main__':
    import sys
    from branch_cover import load
    data = load(sys.argv[1])
    for p in (5,7,11,13,17,19,23,31):
        for d,t in enumerate(audit(p),3):
            assert data[d,p] == t, (d,p,t,data[d,p])
        print('checked',p,flush=True)

    for d,t in enumerate(audit(53,48),3):
        assert data[d,53][48] == t[48]
    print('checked 53 at R = 48')
