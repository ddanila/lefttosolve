"""Incremental intersection of globally labelled backward tree patterns."""
from collections import Counter
import json
from itertools import product
from math import lcm, prod

from higher_branch import full
from cubic_sieve import primes
from nonmonic import targets
from valuation_cover import order, windows, survivor


def load(path):
    with open(path) as rows:
        result = {(d,p): t for d,p,t in map(json.loads,rows)}
    for d in (3,4):
        for p in primes(97)[1:]:
            t = result[d,p]
            assert len(t) == p and all(0 <= x <= full(d) for x in t)
    return result


def refine(a,base,free,periods,rows,d,tables,places=None):
    # Enumerate a common small period first. Above it lift lazily
    # until one simultaneous witness is found or the tree is exhausted.
    ps = [p for p in (primes(97)[1:] if places is None else places) if a*base % p]
    core = [p for p in ps if p <= 19 or p == 31]
    steps = tuple(lcm(m,*(order(b,p) for p in core)) for m,b in zip(periods,free))
    def allowed(p,js):
        r = base*pow(a,-4,p)*prod(pow(b,j,p) for b,j in zip(free,js))
        return tables[d,p][r % p]
    def lift(js,mods,keep,places):
        if not places:
            return js,keep
        def enlarge(p):
            return tuple(lcm(m,order(b,p)) for m,b in zip(mods,free))
        p = min(places,key=lambda p: prod(enlarge(p)))
        nxt = enlarge(p)
        for t in product(*(range(j,n,m) for j,n,m in zip(js,nxt,mods))):
            bits = keep & allowed(p,t)
            if bits:
                hit = lift(t,nxt,bits,places-{p})
                if hit:
                    return hit
        return None

    total = live = 0
    hit = None
    for row in rows:
        for js in product(*(range(j,n,m) for j,n,m in zip(row,steps,periods))):
            total += 1
            keep = full(d)
            for p in core:
                keep &= allowed(p,js)
            if keep:
                live += 1
                if not hit:
                    hit = lift(js,steps,keep,set(ps)-set(core))
    if hit:
        js,bits = hit
        assert all(bits & allowed(p,js) == bits for p in ps)
        assert tuple(j%m for j,m in zip(js,periods)) in rows
    return steps,total,live,hit


def campaign(d,tables):
    counts = Counter()
    for a in targets():
        for base,free in windows(a):
            if not free:
                continue
            periods,rows = survivor(a,base,free)
            if not rows:
                continue
            steps,total,live,hit = refine(a,base,free,periods,rows,d,tables)
            counts.update(families=1,total=total,live=live,survivors=int(bool(hit)))
            if not hit or a in (4,121) or len(free) > 1:
                print(d,a,base,free,steps,total,live,hit,flush=True)
    return counts


def chart121(d,tables):
    # Only use R=48 at 53, the independently audited slice.
    places = (7,13,19,23,31,53)
    period = lcm(4,*(order(11,p) for p in places))
    excluded = []
    for k in range(0,period,4):
        keep = full(d)
        for p in places:
            r = -27*pow(11,k-8,p) % p
            if p != 53 or r == 48:
                keep &= tables[d,p][r]
        if not keep:
            excluded.append(k)
    return period,excluded


if __name__ == '__main__':
    import sys
    t = load(sys.argv[1])
    for depth in (3,4):
        counts = campaign(depth,t)
        print(counts)
        assert counts == dict(total=89415,live={3:59540,4:56386}[depth],
                              families=210,survivors=208)
        period,excluded = chart121(depth,t)
        assert period == 8580 and len(excluded) == 19
        assert all(k in excluded for k in range(692,period,780))
        print('121 refined',period,excluded)
