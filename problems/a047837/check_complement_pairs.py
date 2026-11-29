"""Test a complementary-pair construction for Honaker sizes n = 3m + 1."""
from math import comb

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

from check import extremal_suffix, shorter_rows


def witness(m):
    n = 3 * m + 1
    start, entries, total, slack = extremal_suffix(n)
    assert slack == 0
    center = (entries + 1) // 2
    sizes = list(range(m + 1, 2 * m + 1))
    values = [v for v in range(1, entries + 1) if v != center]
    width = len(values)
    constraints = lil_matrix((2 * m + center - 1, m * width))
    for row in range(m):
        for j, value in enumerate(values):
            column = row * width + j
            pair = min(value, 2 * center - value)
            constraints[row, column] = 1
            constraints[m + row, column] = value
            constraints[2 * m + pair - 1, column] = 1
    exact = sizes + [total] * m
    result = milp(np.zeros(m * width), integrality=np.ones(m * width), bounds=Bounds(0, 1),
                  constraints=LinearConstraint(constraints.tocsc(),
                                               exact + [0] * (center - 1),
                                               exact + [1] * (center - 1)),
                  options={"time_limit": 15})
    assert result.x is not None, (n, result.message)
    short = [[v for j, v in enumerate(values) if result.x[i * width + j] > 0.5]
             for i in range(m)]
    used_pairs = {min(v, 2 * center - v) for row in short for v in row}
    assert len(used_pairs) == sum(sizes)
    unused = iter(sorted(set(range(1, center)) - used_pairs))
    suffix = dict(zip(sizes, short, strict=True))
    for size, small in zip(sizes, short, strict=True):
        long_size = 4 * m + 2 - size
        large = [2 * center - v for v in small]
        for _ in range(2 * m + 1 - size):
            pair = next(unused)
            large.extend((pair, 2 * center - pair))
        suffix[long_size] = large
    middle = [center]
    for pair in unused:
        middle.extend((pair, 2 * center - pair))
    suffix[2 * m + 1] = middle
    rows = shorter_rows(start - 1, entries + 1, total)
    rows.extend(suffix[size] for size in range(start, n + 1))
    assert all(len(row) == i and sum(row) == total for i, row in enumerate(rows, 1))
    assert len(set().union(*map(set, rows))) == comb(n + 1, 2)
    return n, total


if __name__ == "__main__":
    for m in range(1, 9):
        print(witness(m), flush=True)
