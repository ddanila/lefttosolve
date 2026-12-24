"""Path test in every simple residue field of a depressed cubic."""

from functools import lru_cache
from itertools import product

from branch_sieve import factors
from cubic_monic import possible
from cubic_sieve import certificate, primes
from valuation_cover import mul, sqrt_field


def failure(u, f, p):
    def shift(j):
        a, b, c = 3 * j, 3 * j * j, j**3 + u * j
        if len(f) == 2:
            return ((c - a * f[0]) % p, (b - a * f[1]) % p)
        return c % p, b % p, a % p

    states = {tuple(-x % p for x in shift(1))}
    half = (p + 1) // 2
    for j in range(1, p):
        a, b = shift(1 - j), shift(-j)
        sq = mul(a, a, f, p)
        nxt = set()
        for z in states:
            h = tuple((x + 4 * y) % p for x, y in zip(sq, mul(b, z, f, p)))
            w = sqrt_field(h, f, p)
            if w is not None:
                for s in (-1, 1):
                    t = tuple((s * x - y) * half % p for x, y in zip(w, a))
                    if not any(t):
                        return 0
                    nxt.add(t)
        if not nxt:
            return j
        states = nxt
    return 0


@lru_cache(None)
def passed(p):
    for_u = [[] for _ in range(p)]
    for u, v in product(range(p), repeat=2):
        r = ((1 + u) ** 2 * (1 + 4 * u) + 27 * v * v) % p
        if not r:
            continue
        fs = list(factors(u, v, p))
        row = (1, 0, u, v)
        if any(len(f) == 1 for f in fs) and (
            certificate(row, [p], p) or not possible(row, p)
        ):
            continue
        if (4 * u**3 + 27 * v * v) % p and any(
            len(f) > 1 and failure(u, f, p) for f in fs
        ):
            continue
        for_u[r].append((u, v))
    return for_u


def projection(p, depth):
    from higher_branch import full, mask

    out = [0] * p
    for r, rows in enumerate(passed(p)):
        for u, v in rows:
            out[r] |= mask(u, v, p, depth)
            if out[r] == full(depth):
                break
    return out


def search(a, base, free, periods, rows, tables, depth=4):
    """Lift only as needed. Failed subtrees depend only on shared residues."""
    from math import gcd, lcm, prod

    from higher_branch import full
    from valuation_cover import order

    todo = {p: tuple(order(b, p) for b in free) for p in tables if a * base % p}
    levels = []
    mods = periods
    while todo:

        def enlarge(p, mods=mods):
            return tuple(map(lcm, mods, todo[p]))

        p = min(todo, key=lambda p: (prod(enlarge(p)), p))
        key = tuple(gcd(m, lcm(*col)) for m, col in zip(mods, zip(*todo.values())))
        nxt = enlarge(p)
        levels.append((p, key, mods, nxt))
        del todo[p]
        mods = nxt

    def allowed(p, js):
        r = base * pow(a, -4, p) * prod(pow(b, j, p) for b, j in zip(free, js))
        return tables[p][r % p]

    dead = set()

    def visit(i, js, bits):
        if i == len(levels):
            return js, bits
        p, key, m, n = levels[i]
        state = (i, tuple(j % k for j, k in zip(js, key)), bits)
        if state in dead:
            return None
        for t in product(*(range(j, y, x) for j, x, y in zip(js, m, n))):
            mask = bits & allowed(p, t)
            if mask:
                hit = visit(i + 1, t, mask)
                if hit:
                    return hit
        dead.add(state)
        return None

    for row in rows:
        hit = visit(0, row, full(depth))
        if hit:
            js, bits = hit
            assert tuple(j % m for j, m in zip(js, periods)) in rows
            assert all(bits & allowed(p, js) == bits for p, *_ in levels)
            return hit
    return None


PLACES = primes(97)[1:] + [109, 113, 127, 181, 211, 241, 271, 281]


def tables(rows, depth):
    from higher_branch import full, mask

    out = {p: [0] * p for p in PLACES}
    for p, u, v in rows:
        r = ((1 + u) ** 2 * (1 + 4 * u) + 27 * v * v) % p
        assert r and 0 <= u < p and 0 <= v < p
        if out[p][r] != full(depth):
            out[p][r] |= mask(u, v, p, depth)
    return out


def audit(data, depth, cases):
    from branch_cover import refine
    from valuation_cover import survivor

    old = {(depth, p): v for p, v in data.items()}
    live = []
    for a, base, free in cases:
        periods, rows = survivor(a, base, free)
        hit = search(a, base, free, periods, rows, data, depth)
        if hit:
            live.append((a, base, free))
            print(depth, a, base, free, hit[0], flush=True)
        else:
            # Independent, uncompressed lift for every rejection.
            assert refine(a, base, free, periods, rows, depth, old, data)[-1] is None
    return live


def main():
    import subprocess
    import sys

    from nonmonic import targets
    from valuation_cover import survivor, windows

    if not __debug__:
        raise RuntimeError("Run the replay with assertions enabled")
    raw = subprocess.check_output([sys.argv[1], *map(str, PLACES)], text=True)
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert {p for p, _, _ in rows} == set(PLACES)
    print(len(rows), "local pairs", flush=True)
    t = tables(rows, 4)
    for p in PLACES:
        if p <= int(sys.argv[2]):
            assert t[p] == projection(p, 4), p
    cases = [(a, b, f) for a in targets() for b, f in windows(a) if f]
    assert len(cases) == 586
    cases = [(a, b, f) for a, b, f in cases if survivor(a, b, f)[1]]
    assert len(cases) == 210
    for bound, n in ((31, 199), (59, 164), (97, 64)):
        small = {p: v for p, v in t.items() if p <= bound}
        assert (
            sum(
                search(a, b, f, *survivor(a, b, f), small) is not None
                for a, b, f in cases
            )
            == n
        )
    live = audit(t, 4, cases)
    both = {(72, s, (2, 3)) for s in (-1, 1)}
    assert set(live) == both | {(72, -1, (2,))}
    assert set(audit(tables(rows, 5), 5, live)) == both
    print("586 -> 210 -> 3 -> 2 families")


if __name__ == "__main__":
    main()
