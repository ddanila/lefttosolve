"""Find and verify small Honaker triangles at the claimed lower bound."""
from math import comb

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix


def extremal_suffix(n):
    start = n // 3 + 1
    rows = n - start + 1
    entries = comb(n + 1, 2) - comb(start, 2)
    total = comb(entries + 1, 2)
    bound = (total + rows - 1) // rows
    return start, entries, bound, rows * bound - total


def lower_bound(n):
    return extremal_suffix(n)[2]


def witness(n):
    start, entries, total, slack = extremal_suffix(n)
    constraints = lil_matrix((2 * n + total, n * total))
    for row in range(n):
        for value in range(1, total + 1):
            column = row * total + value - 1
            constraints[row, column] = 1
            constraints[n + row, column] = value
            constraints[2 * n + value - 1, column] = 1
    # The longest rows must contain the forced prefix, and cannot exceed
    # the largest possible entry of a sorted suffix with this slack.
    upper = np.ones(n * total)
    for i in range(n):
        for value in range(1, total + 1):
            if ((i < start - 1 and value <= entries - slack)
                    or (i >= start - 1 and value > entries + slack)):
                upper[i * total + value - 1] = 0
    exact = list(range(1, n + 1)) + [total] * n
    result = milp(np.zeros(n * total), integrality=np.ones(n * total),
                  bounds=Bounds(0, upper),
                  constraints=LinearConstraint(constraints.tocsc(), exact + [0] * total,
                                               exact + [1] * total),
                  options={"time_limit": 15})
    assert result.x is not None, (n, result.message)
    rows = [[v for v in range(1, total + 1) if result.x[i * total + v - 1] > 0.5]
            for i in range(n)]
    assert all(len(row) == i and sum(row) == total for i, row in enumerate(rows, 1))
    assert len(set().union(*map(set, rows))) == comb(n + 1, 2)
    suffix = set().union(*map(set, rows[start - 1:]))
    assert set(range(1, entries - slack + 1)) <= suffix
    assert max(suffix) <= entries + slack
    return total, rows


if __name__ == "__main__":
    for n in range(2, 513):
        brute_bound = max(
            (comb(comb(n + 1, 2) - comb(r, 2) + 1, 2) + n - r) // (n - r + 1)
            for r in range(1, n)
        )
        assert lower_bound(n) == brute_bound, n
    for n in range(1, 17):
        print(n, witness(n), flush=True)
