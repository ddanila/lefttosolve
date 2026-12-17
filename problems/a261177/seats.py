"""Enumerate near-optimal signed placements with exact seat occupancy."""

import json
from functools import lru_cache
from itertools import product
from pathlib import Path

from bounds import Board, RECORDS, norm, orbit, phi


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def merge(left, right, slack):
    # First maximize without checking collisions. Conditional on the
    # vector sum, any larger loss is permanent even in the relaxation.
    top = {}
    for a, (v, _) in left.items():
        for b, (w, _) in right.items():
            c = add(a, b)
            if c not in top or top[c] < v + w:
                top[c] = v + w
    out = {c: (v, {}) for c, v in top.items()}
    for a, (v, xs) in left.items():
        for b, (w, ys) in right.items():
            best, masks = out[add(a, b)]
            extra = best - v - w
            if extra > slack:
                continue
            for x, u in xs.items():
                if u + extra > slack:
                    continue
                for y, t in ys.items():
                    loss = u + t + extra
                    if x & y or loss > slack:
                        continue
                    key = x | y
                    if loss < masks.get(key, slack + 1):
                        masks[key] = loss
    return out


def close(table, factor, slack):
    best = max(v - factor * norm(p) for p, (v, _) in table.items())
    out = {}
    for p, (v, masks) in table.items():
        extra = best - v + factor * norm(p)
        if extra <= slack:
            for m, loss in masks.items():
                if loss + extra < out.get(m, slack + 1):
                    out[m] = loss + extra
    return best, out


def close_pair(left, right, factor, slack):
    # Apply the penalty before joining masks, so impossible vector
    # pairs never generate a Cartesian product of placements.
    scores = [
        (v + w - factor * norm(add(a, b)), xs, ys)
        for a, (v, xs) in left.items()
        for b, (w, ys) in right.items()
    ]
    top = max(s for s, _, _ in scores)
    out = {}
    for value, xs, ys in scores:
        extra = top - value
        if extra > slack:
            continue
        for x, u in xs.items():
            if u + extra > slack:
                continue
            for y, t in ys.items():
                loss = u + t + extra
                if loss > slack or x & y:
                    continue
                key = x | y
                if loss < out.get(key, slack + 1):
                    out[key] = loss
    return top, out


def emit_lean(n, slack, ceiling, rents, rows):
    """Output a Lean fragment for the terminal table, after Join.lean."""
    assert all(w >= 0 for w in rents)
    assert (ceiling - slack) % 4 == 0
    score = (ceiling - slack) // 4
    entries = ",\n  ".join(f"({m}, {loss})" for m, loss in sorted(rows))
    return f"""namespace Delacorte
def rents{n} : List ℕ := {rents}

def rows{n} : Table := [
  {entries}]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem terminal{n} : checkFinal {slack} rents{n} rows{n} = true := by
  decide +kernel

theorem limit{n} {{feasible : ℕ → ℕ → Prop}} (cov : Covers {slack} feasible rows{n})
    {{mask loss score : ℕ}} (h : feasible mask loss)
    (account : 4 * score + loss + unused rents{n} mask ≤ {ceiling}) :
    score ≤ {score} := by
  have bound := final_sound cov terminal{n} h
  omega

#print axioms limit{n}
end Delacorte
"""


def emit_join(n, slack, shift, left, right):
    """Retain the original packed masks, including the even-label field."""
    def entries(table):
        return ",\n  ".join(f"({m}, {loss})" for m, loss in sorted(table))

    chunks = []
    left = sorted(left)
    for i in range(0, len(left), 96):
        chunks.append(f"""def block{n}_{i} : Table := [
  {entries(left[i:i+96])}]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem part{n}_{i} :
    checkJoin {slack} (clearHigh {n}) (evenPenalty {n} {shift}) block{n}_{i} right{n} rows{n} = true := by
  decide +kernel
""")
    union = f"block{n}_0"
    proof = f"part{n}_0"
    for i in range(96, len(left), 96):
        union = f"({union} ++ block{n}_{i})"
        proof = f"(join_append {proof} part{n}_{i})"
    blocks = "\n".join(chunks)
    return f"""namespace Delacorte
def right{n} : Table := [
  {entries(right)}]

{blocks}
def left{n} : Table := {union}

theorem lastJoin{n} :
    checkJoin {slack} (clearHigh {n}) (evenPenalty {n} {shift}) left{n} right{n} rows{n} = true :=
  {proof}

theorem packed{n} {{left right : ℕ → ℕ → Prop}}
    (l : Covers {slack} left left{n}) (r : Covers {slack} right right{n})
    {{mask loss score : ℕ}}
    (h : combine (clearHigh {n}) (evenPenalty {n} {shift}) left right mask loss)
    (account : 4 * score + loss + unused rents{n} mask ≤ {4 * RECORDS[n] + slack}) :
    score ≤ {RECORDS[n]} :=
  limit{n} (join_sound l r lastJoin{n}) h account

#print axioms packed{n}
end Delacorte
"""


def compatible_cost(rows, low, slack, limit=512):
    """Lower bound on the loss of one future group given occupied seats.

    Index distinct seat masks by increasing price, ignoring deferred fields.
    Any omitted mask costs at least the last retained price. If the table
    is exhausted, slack + 1 suffices to reject an impossible continuation.
    """
    assert limit > 0
    options = sorted((cost, key) for key, cost in rows.items())
    prices = []
    blocked = {}
    seen = set()
    for w, y in options:
        mask = y & low
        if mask in seen:
            continue
        if len(prices) == limit:
            break
        seen.add(mask)
        while mask:
            bit = mask & -mask
            blocked[bit] = blocked.get(bit, 0) | (1 << len(prices))
            mask -= bit
        prices.append(w)
    fallback = prices[-1] if len(prices) == limit else slack + 1
    # Each byte lookup marks all rows conflicting with any seat in it.
    tables = []
    for shift in range(0, low.bit_length(), 8):
        tab = [0]
        for j in range(8):
            b = blocked.get(1 << (shift + j), 0)
            tab += [x | b for x in tab]
        tables.append(tab)
    full = (1 << len(prices)) - 1

    def least(mask):
        candidates = full
        for tab in tables:
            candidates &= ~tab[mask & 255]
            mask >>= 8
        if not candidates:
            return fallback
        return prices[(candidates & -candidates).bit_length() - 1]

    return least


def fits(used, remaining, bounds):
    # Ignore conflicts among future groups and their nonnegative penalties.
    for cost in bounds:
        remaining -= cost(used)
        if remaining < 0:
            return False
    return True


def required_seats(roots, groups, rents, slack):
    """For each completed root, seats that cannot be filled later at each residual budget."""
    # A remaining seat can go to a free label or to a later component.
    # Ignore all conflicts and penalties, which only makes more choices possible.
    minimum = min(rents)
    possible = [0] * (slack + 1)
    for k, w in enumerate(rents):
        if w - minimum <= slack:
            possible[w - minimum] |= 1 << k
    full = (1 << len(rents)) - 1
    required = {}
    for i in reversed(roots):
        covered = 0
        required[i] = []
        for mask in possible:
            covered |= mask
            required[i].append(full ^ covered)
        for mask, w in groups[i].items():
            assert 0 <= w <= slack
            possible[w] |= mask & full
    return required


def solve(n, slack, fragments=None, *, strict=False):
    board = Board(n)
    data = json.loads(Path(__file__).with_name("prices.json").read_text())
    scale = data["scale"]
    assert all(v % scale == 0 for v in data[str(n)])
    prices = [v // scale for v in data[str(n)]]
    cells = list(product(range(1 - n, n, 2), repeat=2))
    rent = dict(zip(board.cells, prices, strict=True))
    empty = {(0, 0): (0, {0: 0})}
    size = n * n
    low = (1 << size) - 1

    def component(tree):
        i, children = tree
        # Each field has one bit per seat. Field zero records occupied
        # seats, the others record multiples of still unpaid divisors.
        # Overlap in any field implies overlap in field zero.
        tag = 1 + sum(1 << (size * j) for j, d in enumerate(extra, 1) if i % d == 0)
        # Fix the first root in one octant by a square symmetry.
        table = {
            a: (board.weights[i] * norm(a) - rent[orbit(*a)], {tag << k: 0})
            for k, a in enumerate(cells)
            if i != roots[0] or 0 <= a[0] <= a[1]
        }
        for d, sub in children:
            parts = [empty, empty]
            for j, t in sub.items():
                k = (j // d) % 2
                parts[k] = merge(parts[k], component(t), slack)
            if size // d >= 4:
                even = parts[0]
                if (i // d) % 2:
                    parts[0] = {
                        p: (v - phi(2 * d) * norm(p), ids)
                        for p, (v, ids) in even.items()
                    }
                else:
                    for a, (v, ids) in table.items():
                        group = merge({a: (v, ids)}, even, slack)
                        group = {
                            p: (w - phi(2 * d) * norm(p), js)
                            for p, (w, js) in group.items()
                        }
                        table[a] = close_pair(group, parts[1], phi(d), slack)
                    continue
            other = merge(*parts, slack)
            for a, value in table.items():
                table[a] = close_pair({a: value}, other, phi(d), slack)
        return table

    if n == 7:
        roots = [9, 8, 14, 6, 11, 4, 35, 5, 25, 7, 49, 13, 3, 17, 19, 23, 2]
        finish = {8: 8, 49: 7, 6: 6, 4: 4, 25: 5, 2: 2, 3: 3}
    elif n == 8:
        roots = [
            12,
            14,
            8,
            9,
            6,
            25,
            10,
            35,
            7,
            49,
            11,
            5,
            13,
            4,
            17,
            19,
            3,
            23,
            29,
            31,
            2,
        ]
        finish = {8: 8, 9: 9, 10: 10, 49: 7, 6: 6, 5: 5, 4: 4, 3: 3, 2: 2}
    else:
        raise ValueError(n)
    extra = list(finish.values())
    assert len(set(roots)) == len(roots)
    assert len(set(extra)) == len(extra)
    assert sorted(extra) == list(range(2, size // 6 + 1))

    # Check that every divisor penalty occurs exactly once and only
    # after all of its multiples have been placed.
    owners = {}
    factors = []

    def visit(tree, root):
        i, children = tree
        assert i not in owners
        owners[i] = root
        for d, group in children:
            assert {i, *group} == set(range(d, size + 1, d))
            factors.append(d)
            if size // d >= 4:
                factors.append(2 * d)
            for child in group.values():
                visit(child, root)

    for tree in board.trees:
        visit(tree, tree[0])
    assert sorted(owners) == list(range(1, size + 1))
    assert sorted(factors + extra) == list(range(2, size // 2 + 1))
    for last, d in finish.items():
        assert max(
            roots.index(owners[i]) for i in range(d, size + 1, d)
        ) == roots.index(last)

    maxima = board.maxima(prices, 1)
    groups = {}
    for tree, (value, _) in zip(board.trees, maxima, strict=True):
        if tree[0] in roots:
            best, groups[tree[0]] = close(component(tree), 0, slack)
            assert best == value

    @lru_cache(None)
    def penalty(d, bits):
        selected = [a for k, a in enumerate(cells) if (bits >> k) & 1]
        assert len(selected) == size // d
        return phi(d) * (
            norm(tuple(map(sum, zip(*selected))))
            - (2 if n % 2 == 0 and size // d % 2 else 0)
        )

    rents = [rent[orbit(*a)] - size * norm(a) for a in cells]
    if strict:
        assert fragments is None
        required = required_seats(roots, groups, rents, slack)
        costs = {j: compatible_cost(groups[j], low, slack) for j in roots[1:]}
    sets = {0: 0}
    for pos, i in enumerate(roots):
        if i == 2 and fragments is not None:
            assert roots[-1] == 2 and finish[2] == 2
            last_join = emit_join(n, slack, size * (extra.index(2) + 1),
                                  sets.items(), groups[i].items())
        options = sorted((w, y) for y, w in groups[i].items())
        new = {}
        for x, v in sets.items():
            for w, y in options:
                if v + w > slack:
                    break
                if x & y:
                    continue
                key = x | y
                loss = v + w
                if i in finish:
                    d = finish[i]
                    shift = size * (extra.index(d) + 1)
                    loss += penalty(d, (key >> shift) & low)
                    key &= ~(low << shift)
                if strict and (loss > slack or required[i][slack - loss] & ~key):
                    continue
                if loss < new.get(key, slack + 1):
                    new[key] = loss
        if strict and pos + 1 < len(roots):
            bounds = [costs[j] for j in roots[pos + 1:]]
            sets = {k: v for k, v in new.items() if fits(k & low, slack - v, bounds)}
        else:
            sets = new
        print(n, i, len(groups[i]), len(sets), flush=True)
    ceiling = (
        sum(v for v, _ in maxima) + sum(rent[orbit(*a)] for a in cells) - board.floor
    )
    free = [i for i in board.weights if i == 1 or (i > size // 2 and phi(i) == i - 1)]
    assert sorted(i for i, root in owners.items() if root not in roots) == free
    assert all(board.weights[i] == size for i in free)
    if fragments is not None:
        fragments.append(emit_lean(n, slack, ceiling, [w - min(rents) for w in rents], sets.items()))
        fragments.append(last_join)
    adjusted = []
    for mask, loss in sets.items():
        assert mask.bit_count() + len(free) == size and mask <= low
        adjusted.append(
            loss
            + sum(w - min(rents) for j, w in enumerate(rents) if not (mask >> j) & 1)
        )
    print(
        "minimum",
        min(adjusted, default=None),
        "in budget",
        sum(x <= slack for x in adjusted),
    )
    return (ceiling - min([slack + 1] + adjusted)) // 4


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strict", action="store_true", help="only search for strict record improvements")
    mode.add_argument("--lean", type=Path, help="write the terminal Lean certificates")
    args = parser.parse_args()
    fragments = [] if args.lean else None
    for side, budget in [(7, 200), (8, 220)]:
        slack = budget - 4 if args.strict else budget
        bound = solve(side, slack, fragments, strict=args.strict)
        assert bound == RECORDS[side]
        print("Upper bound", side, bound, flush=True)
    if args.lean:
        args.lean.write_text("\n".join(fragments))
