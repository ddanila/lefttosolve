"""Find and verify small Honaker triangles at the claimed lower bound."""
from math import comb

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix


def lower_bound(n):
    if n == 1:
        return 1
    return max((comb(comb(n + 1, 2) - comb(r, 2) + 1, 2) + n - r)
               // (n - r + 1) for r in range(1, n))


def witness(n):
    total = lower_bound(n)
    constraints = lil_matrix((2 * n + total, n * total))
    for row in range(n):
        for value in range(1, total + 1):
            column = row * total + value - 1
            constraints[row, column] = 1
            constraints[n + row, column] = value
            constraints[2 * n + value - 1, column] = 1
    exact = list(range(1, n + 1)) + [total] * n
    result = milp(np.zeros(n * total), integrality=np.ones(n * total),
                  bounds=Bounds(0, 1),
                  constraints=LinearConstraint(constraints.tocsc(), exact + [0] * total,
                                               exact + [1] * total),
                  options={"time_limit": 15})
    assert result.x is not None, (n, result.message)
    rows = [[v for v in range(1, total + 1) if result.x[i * total + v - 1] > 0.5]
            for i in range(n)]
    assert all(len(row) == i and sum(row) == total for i, row in enumerate(rows, 1))
    assert len(set().union(*map(set, rows))) == comb(n + 1, 2)
    return total, rows


if __name__ == "__main__":
    for n in range(1, 9):
        print(n, witness(n), flush=True)
