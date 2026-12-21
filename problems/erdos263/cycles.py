"""Overlapping rise graphs. Run with the sorted output of Triples.cpp on stdin."""
from collections import defaultdict
from functools import lru_cache
from math import isqrt
import sys

from mergers import primes
from overlap import ancestors
from words import primitive


def square(n):
    return n >= 0 and isqrt(n)**2 == n


@lru_cache(None)
def sieve(mod, limit):
    """Mask of c in [1,limit] with base+step*c a square modulo mod."""
    squares = {i*i % mod for i in range(mod)}
    pattern = sum(1 << i for i in range(0, limit, mod))
    mask = (1 << limit) - 1
    return [[mask & (pattern * sum(1 << (i-1) for i in range(1, mod+1)
                                   if (base+step*i) % mod in squares))
             for step in range(mod)] for base in range(mod)]


def independent(limit):
    """Rebuild the entire triple list using modular sieves and exact isqrt."""
    tabs = [(m, sieve(m, limit)) for m in (64, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)]
    for b in range(1, limit+1):
        base = b**4
        rows = [(m, tab[base % m]) for m, tab in tabs]
        for a in range(1, limit+1):
            step = 4*b*(a*a+b*b)
            plus = minus = (1 << limit)-1
            for m, row in rows:
                plus &= row[step % m]
                minus &= row[-step % m]
                if not (plus or minus):
                    break
            bits = plus | minus
            while bits:
                c = (bits & -bits).bit_length()
                bits &= bits-1
                if a == b == c:
                    continue
                if square(base+step*c) or square(base-step*c):
                    yield a, b, c


def recurrent(edges):
    """Return all edges inside strongly connected components (Kosaraju)."""
    out, back = defaultdict(list), defaultdict(list)
    for e in edges:
        out[e[:-1]].append(e[1:])
        back[e[1:]].append(e[:-1])
    order, seen = [], set()
    for start in list(out):
        stack = [(start, False)]
        while stack:
            v, done = stack.pop()
            if done:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((u, False) for u in out[v])
    comp = {}
    for start in reversed(order):
        stack = [start]
        while stack:
            v = stack.pop()
            if v not in comp:
                comp[v] = start
                stack.extend(back[v])
    kept = [e for e in edges if comp[e[:-1]] == comp[e[1:]]]
    return kept, len({comp[e[:-1]] for e in kept})


def extend(core, limit):
    """Restore constant triples before joining on the two shared entries."""
    edges = core + [(i, i, i) for i in range(1, limit+1)]
    out = defaultdict(list)
    for a, b, c in edges:
        out[a, b].append(c)
    for a, b, c in edges:
        for d in out[b, c]:
            if not a == b == c == d:
                yield a, b, c, d


POOL = primes(5000)


@lru_cache(None)
def certificate(word):
    roots, dead = ancestors(word)
    if roots:
        return None
    return next((p for p in POOL
                 if all(sum(word[i:-1]) % p for i in range(len(word)-1))
                 and all(pow(d, (p-1)//2, p) == p-1 for d in dead)), None)


def verify(word, p):
    """Direct evaluation of every initial state over the certificate field."""
    u = -sum(word[:-1])
    states = set(range(p))
    for d in word[:-1]:
        inv = pow(u, -1, p)
        u += d
        states = {x*(x+u)*inv % p for x in states}
    return -word[-1] % p not in states


def trim(edges):
    """Independent check with sources and sinks deleted in successive rounds."""
    while edges:
        sources = {e[:-1] for e in edges}
        targets = {e[1:] for e in edges}
        new = [e for e in edges if e[1:] in sources and e[:-1] in targets]
        if len(new) == len(edges):
            break
        edges = new
    return edges


def audit(edges, limit, emit=False):
    core, count = recurrent(edges)
    kept, killed = [], {}
    for e in extend(core, limit):
        w = primitive(tuple(x*x for x in e))
        p = certificate(w)
        if p is None:
            kept.append(e)
            continue
        killed[w] = p
    for w, p in killed.items():
        # A singular earlier height can be avoided in the Dirichlet progression.
        # Also demand an independently evaluable prime for every rejection.
        if any(sum(w[i:-1]) % p == 0 for i in range(3)) or not verify(w, p):
            raise ValueError((w, p))
    if emit:
        for w, p in sorted(killed.items()):
            print(*w, p, file=sys.stderr)
    surviving, _ = recurrent(kept)
    # A second algorithm omits SCC decomposition. Check the larger graph
    # directly, also recomputing modular tests for the additional windows.
    broader = trim(edges)
    if not set(core).issubset(broader):
        raise ValueError("lost a recurrent edge")
    left = []
    for e in extend(broader, limit):
        w = primitive(tuple(x*x for x in e))
        p = certificate(w)
        if p is None:
            left.append(e)
        elif not verify(w, p):
            raise ValueError((w, p))
    if trim(left):
        raise ValueError("cycle in independent check")
    return (len(edges), count, len(core), len(killed), max(killed.values(), default=0),
            len(kept), len(surviving))


def ranking(limit):
    """Longest incoming path. The row at i packs the ranks (i,j) in base 32."""
    edges = list(independent(limit))
    rank = defaultdict(int)
    for _ in range(limit**2):
        changed = False
        for a, b, c in edges:
            if rank[b, c] <= rank[a, b]:
                rank[b, c] = rank[a, b]+1
                changed = True
        if not changed:
            if max(rank.values(), default=0) >= 32:
                raise ValueError("rank does not fit")
            return [sum(rank[i, j] << (5*(j-1)) for j in range(1, limit+1))
                    for i in range(1, limit+1)]
    raise ValueError("cycle")


if __name__ == "__main__":
    triples = [tuple(map(int, row.split())) for row in sys.stdin]
    if sorted(triples) != sorted(independent(1000)):
        raise ValueError("triple enumeration disagreement")
    for n in (12, 50, 71, 72, 100, 200, 500, 750, 1000):
        report = audit([e for e in triples if max(e) <= n], n, emit=n == 1000)
        print(n, *report)
        if report[-1]:
            raise ValueError("a changing component survives")
