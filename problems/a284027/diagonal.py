"""Reproduce the two-site test of independent perturbations for Rule 782.

The four runs have full square symmetry. We store the nonnegative quadrant,
reflect across the axes, and simulate to T_END with one spare row and column.
"""
import numpy as np


A, B = (22, 12), (23, 13)
RUNS = ((), (A,), (B,), (A, B))
T_START, T_END = 128, 316


def experiment():
    grid = np.zeros((len(RUNS), T_END + 2, T_END + 2), dtype=np.uint8)
    grid[:, 0, 0] = 1
    rule = np.array([(782 >> i) & 1 for i in range(10)], dtype=np.uint8)
    first_loss = [None] * len(RUNS)
    changed = {}
    for t in range(1, T_END + 1):
        inside = grid[:, :-1, :-1]
        count = grid[:, 1:, :-1] + grid[:, :-1, 1:]
        count[:, 1:] += grid[:, :-2, :-1]
        count[:, 0] += grid[:, 1, :-1]
        count[:, :, 1:] += grid[:, :-1, :-2]
        count[:, :, 0] += grid[:, :-1, 1]
        inside[:] = rule[inside + 2 * count]
        if t == T_START:
            assert (grid[(0,) + A], grid[(0,) + B]) == (1, 0)
            for run, changes in enumerate(RUNS):
                for x, y in changes:
                    changed[run, x, y] = 1 - int(grid[run, x, y])
        if t in (T_START, T_START + 1):
            # One update on the active colour, held for its paired tick.
            for (run, x, y), bit in changed.items():
                grid[run, x, y] = grid[run, y, x] = bit
        if t >= 19:
            for run, bit in enumerate(grid[:, 2, 1]):
                if not bit and first_loss[run] is None:
                    first_loss[run] = t
    return first_loss


if __name__ == "__main__":
    result = experiment()
    print("first off, t = 19..316, for unaltered / A / B / both", result)
    assert result == [None, None, None, 183]
