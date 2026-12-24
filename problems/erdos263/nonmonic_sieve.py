"""Optional Mordell-Weil cross-check. No input from the trace enumeration."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
import sys

from cubic_monic import add, possible
from cubic_sieve import primes, tables, value
from nonmonic import targets, cases


@lru_cache(None)
def allowed(p, r):
    # Work in the model divided by A^2 and A^3 at good primes away from A.
    out = set()
    order = 1
    for x in range(p):
        for y in tables(p)[(x**3+9*x*x+432*r) % p]:
            order += 1
            row = (1, 0, (-x*pow(12, -1, p)-1) % p, y*pow(108, -1, p) % p)
            # If rootless, b_i=F(i+1)/F(i) closes a unit cycle.
            if all(value(row, i) % p for i in range(p)) or possible(row, p):
                out.add((x, y))
    assert order < 83
    return order, out


def reduce_point(point, a, r, p):
    x, u, y, v = point
    if not u % p or not v % p:
        assert u % p == v % p == 0
        return None
    x = x*pow(u*a*a, -1, p) % p
    y = y*pow(v*a**3, -1, p) % p
    assert (y*y-x**3-9*x*x-432*r) % p == 0
    return x, y


def closure(base, steps, p):
    states = set(base)
    for step in steps:
        q = set(states)
        while q:
            q = {add(t, step, p) for t in q} - states
            states.update(q)
    return states


def rejects(a, I, rank, generators):
    data = []
    for p in primes(61)[1:]:
        if (a*I*(a**4+4*I)) % p == 0:
            continue
        r = I*pow(a, -4, p) % p
        order, good = allowed(p, r)
        points = [reduce_point(t, a, r, p) for t in generators]
        images = closure({None}, points, p)
        if images.isdisjoint(good):
            return [1, [p]]
        data.append((p, order, points, good))
    # Keep one vector of free coefficients mod M across all primes.
    # Allow all torsion separately at each prime (a safe relaxation).
    for m in (2, 3, 5, 4, 6, 12, 20, 30, 60):
        if not rank or m**rank > 3000:
            continue
        left = set(product(range(m), repeat=rank))
        used = []
        for p, order, points, good in data:
            if all(order % q for q in (2, 3, 5) if m % q == 0):
                continue
            rows = []
            for t in points[:rank]:
                row = [None]
                for _ in range(m):
                    row.append(add(row[-1], t, p))
                rows.append(row)
            subgroup = closure({None}, points[rank:]+[row[m] for row in rows], p)
            feasible = {add(x, h, p) for x in good for h in subgroup}
            def valid(v):
                t = None
                for row, i in zip(rows, v):
                    t = add(t, row[i], p)
                return t in feasible
            keep = {v for v in left if valid(v)}
            if len(keep) < len(left):
                used.append(p)
            if not keep:
                return [m, used]
            left = keep
    return None


def survey(path):
    counts = Counter()
    seen = set()
    with open(path) as f:
        for line in f:
            a, r, status, *fields = json.loads(line)
            assert (a, r) not in seen
            seen.add((a, r))
            if status == 'checked':
                rank, torsion, generators = fields
                proof = rejects(a, r, rank, generators)
                print(json.dumps([a, r, rank, torsion, proof]))
                counts[rank, bool(proof)] += 1
            else:
                counts[status] += 1
    assert seen == {(a, r) for a in targets() for r in cases(a)}
    return counts


if __name__ == '__main__':
    if len(sys.argv) == 1:
        for leading in targets():
            for resultant in cases(leading):
                print([leading, resultant])
    else:
        print(survey(sys.argv[1]), file=sys.stderr)
