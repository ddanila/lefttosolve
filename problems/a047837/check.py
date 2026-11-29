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


def check_suffix_slack(n):
    start, entries, total, slack = extremal_suffix(n)
    missing = entries + 1 - slack
    count = 0
    for row in range(n, start - 1, -1):
        count += row
        smallest_sum = comb(count + 1, 2) + max(0, count + 1 - missing)
        assert smallest_sum <= (n - row + 1) * total, (n, row)


def shorter_rows(count, cutoff, total):
    rows = []
    reserved = set()
    first_unused = cutoff + 1
    for size in range(count, 0, -1):
        row = []
        while len(row) < size - 1:
            if first_unused not in reserved:
                row.append(first_unused)
            first_unused += 1
        remainder = total - sum(row)
        assert remainder >= first_unused and remainder not in reserved
        reserved.add(remainder)
        rows.append(row + [remainder])
    return rows[::-1]


def witness(n):
    start, entries, total, slack = extremal_suffix(n)
    values = [v for v in range(1, entries + 2) if v != entries - slack + 1]
    sizes = list(range(start, n + 1))
    row_count = len(sizes)
    variables = row_count * entries
    constraints = lil_matrix((2 * row_count + entries, variables))
    for row in range(row_count):
        for index, value in enumerate(values):
            column = row * entries + index
            constraints[row, column] = 1
            constraints[row_count + row, column] = value
            constraints[2 * row_count + index, column] = 1
    exact = sizes + [total] * row_count + [1] * entries
    result = milp(np.zeros(variables), integrality=np.ones(variables),
                  bounds=Bounds(0, 1),
                  constraints=LinearConstraint(constraints.tocsc(), exact, exact),
                  options={"time_limit": 15})
    assert result.x is not None, (n, result.message)
    suffix = [[v for j, v in enumerate(values) if result.x[i * entries + j] > 0.5]
              for i in range(row_count)]
    rows = shorter_rows(start - 1, entries + 1, total) + suffix
    assert all(len(row) == i and sum(row) == total for i, row in enumerate(rows, 1))
    assert len(set().union(*map(set, rows))) == comb(n + 1, 2)
    assert set().union(*map(set, suffix)) == set(values)
    return total, rows


if __name__ == "__main__":
    for n in range(2, 513):
        brute_bound = max(
            (comb(comb(n + 1, 2) - comb(r, 2) + 1, 2) + n - r) // (n - r + 1)
            for r in range(1, n)
        )
        assert lower_bound(n) == brute_bound, n
        check_suffix_slack(n)
    for n in range(1, 25):
        print(n, witness(n), flush=True)
