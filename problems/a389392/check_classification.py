"""Search for a four-tile shape set outside both A389392 constructions."""

from itertools import combinations, pairwise, permutations, product

from z3 import And, If, Int, IntVal, Not, Or, Solver, sat, unsat

n = Int("n")
tiles = [tuple(Int(f"{name}{i}") for name in "bsruv") for i in range(4)]
solver = Solver()
solver.set(timeout=30000)


def select(r, values):
    out = values[-1]
    for i in reversed(range(len(values) - 1)):
        out = If(r == i, values[i], out)
    return out


def limits(tile):
    """Project the vertices onto x, y and x + y for each rotation."""
    b, s, r, u, v = tile
    return tuple(
        select(
            r,
            [
                row[i]
                for row in [
                    (u, u + b, v, v + s, u + v, u + v + b),
                    (u - s, u, v, v + b, u + v, u + v + b),
                    (u - b, u, v, v + b, u + v - s, u + v),
                    (u - b, u, v - s, v, u + v - b, u + v),
                    (u, u + s, v - b, v, u + v - b, u + v),
                    (u, u + b, v - b, v, u + v, u + v + s),
                ]
            ],
        )
        for i in range(6)
    )


def grid(tile, d):
    lx, ux, ly, uy, ls, us = limits(tile)
    return lx, ux - 1, ly, uy - 1, ls - d, us - d - 1


def nonempty(regions):
    """Test all lower/upper comparisons without adding witness variables."""
    lx, ux, ly, uy, ls, us = zip(*regions)
    return And(
        *(a <= b for a in lx for b in ux),
        *(a <= b for a in ly for b in uy),
        *(a <= b for a in ls for b in us),
        *(a + b <= c for a in lx for b in ly for c in us),
        *(a <= b + c for a in ls for b in ux for c in uy),
    )


def board(d):
    return (IntVal(0), n, IntVal(0), n, IntVal(0), n - d - 1)


def outside(region, i):
    result = [-n, n, -n, n, -n, n]
    result[i ^ 1] = region[i] + (-1 if i % 2 == 0 else 1)
    return result


def concrete_feasible(regions):
    lx, ux, ly, uy, ls, us = zip(*regions)
    return (
        max(lx) <= min(ux)
        and max(ly) <= min(uy)
        and max(max(ls), max(lx) + max(ly)) <= min(min(us), min(ux) + min(uy))
    )


def uncovered(model):
    for d in range(2):
        symbolic_board = board(d)
        symbolic_grid = [grid(tile, d) for tile in tiles]
        concrete_board = [model.eval(x).as_long() for x in symbolic_board]
        concrete_grid = [
            [model.eval(x).as_long() for x in region] for region in symbolic_grid
        ]
        size = model.eval(n).as_long()
        for indices in product(range(6), repeat=4):
            restrictions = []
            for region, i in zip(concrete_grid, indices):
                bound = [-size, size, -size, size, -size, size]
                bound[i ^ 1] = region[i] + (-1 if i % 2 == 0 else 1)
                restrictions.append(bound)
            if concrete_feasible([concrete_board, *restrictions]):
                return [
                    symbolic_board,
                    *(outside(region, i) for region, i in zip(symbolic_grid, indices)),
                ]
    return None


def main():
    # Fix a unique tile order, require containment and reject pair overlaps.
    for tile in tiles:
        b, s, r, _, _ = tile
        lx, _ux, ly, _uy, _ls, us = limits(tile)
        solver.add(0 < s, s < b, 0 <= r, r < 6, 0 <= lx, 0 <= ly, us <= n)
    for left, right in pairwise(tiles):
        b, s, *_ = left
        B, S, *_ = right
        solver.add(Or(b < B, And(b == B, s < S)))
    for d in range(2):
        for left, right in combinations(tiles, 2):
            solver.add(Not(nonempty([board(d), grid(left, d), grid(right, d)])))

    # Exclude every labeling that matches either known family.
    for permutation in permutations(tiles):
        (A, a, *_), (B, b, *_), (C, c, *_), (D, d, *_) = permutation
        solver.add(
            Not(And(a + b + c + d == n, A == a + b, B == b + c, C == c + a, D == n))
        )
        solver.add(
            Not(
                And(
                    a + b + c + d == n,
                    A == a + b + c,
                    B == b + c,
                    C == c + d,
                    D == d + a + b,
                )
            )
        )

    # Each added clause rules out a particular uncovered-face pattern
    # for all sides and placements, rather than only the current model.
    for iteration in range(2 * 6**4 + 1):
        verdict = solver.check()
        if verdict == unsat:
            print(
                f"No counterexample in the integer model after {iteration} gap conditions."
            )
            return
        if verdict != sat:
            raise SystemExit(f"Solver inconclusive: {solver.reason_unknown()}")
        model = solver.model()
        witness = uncovered(model)
        if witness is None:
            side = model.eval(n)
            placements = [[model.eval(value) for value in tile] for tile in tiles]
            raise SystemExit(f"Counterexample candidate at side {side}: {placements}")
        solver.add(Not(nonempty(witness)))
        if iteration % 20 == 0:
            print(f"Gap conditions added: {iteration + 1}", flush=True)
    raise SystemExit("Exceeded the number of possible gap patterns.")


if __name__ == "__main__":
    main()
