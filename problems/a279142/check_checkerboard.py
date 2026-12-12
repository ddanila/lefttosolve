"""Cross-check Rule 137 against its normalized form on the first quadrant."""

import numpy as np


def evolve(board, code, background):
    # Reflect only at the two axes. The other edges touch untouched space.
    padded = np.pad(board, 1, mode="reflect")
    padded[-1, :] = background
    padded[:, -1] = background
    count = (padded[1:-1, 2:] + padded[1:-1, :-2]
             + padded[2:, 1:-1] + padded[:-2, 1:-1])
    return (np.uint16(code) >> (board + 2 * count)) & 1, count


def check(limit=512):
    raw = np.zeros((limit + 1, limit + 1), dtype=np.uint16)
    raw[0, 0] = 1
    normalized = raw.copy()
    white = np.indices(raw.shape).sum(axis=0) % 2 == 1
    history = []
    failures = [0] * 4
    for t in range(limit + 1):
        assert np.array_equal(raw, normalized ^ (t % 2)), t
        if t >= 12:
            for y in range(4):
                # Compare the earlier time t-8 at y < x <= t-8.
                shifted = raw[y + 9:t + 1, y]
                original = history[t - 8][y + 1:t - 7, y]
                xs = np.flatnonzero(shifted != original) + y + 1
                if xs.size:
                    assert y == 3 and np.all(xs % 8 == 5), (t, y, xs)
                    failures[y] += xs.size
        history.append(raw[:, :4].copy())
        if t == limit:
            break
        following, count = evolve(raw, 137, t % 2)
        assert not np.any(white & (raw == 1) & (count != 4)), t
        raw = following
        normalized, _ = evolve(normalized, 580 if t % 2 else 886, 0)
    return failures


if __name__ == "__main__":
    result = check()
    assert result == [0, 0, 0, 15006], result
    print("Matching boards through generation 512. Shift failures by row:", result)
