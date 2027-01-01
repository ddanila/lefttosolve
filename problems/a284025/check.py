"""Direct Cartesian time evolution for the A284025 time window."""
from collections import Counter
import numpy as np

def samples(stop=1025):
    size = 2 * stop + 3
    c = stop + 1
    grid = np.zeros((size, size), dtype=np.uint8)
    grid[c, c] = 1
    table = np.array([(782 >> i) & 1 for i in range(10)], dtype=np.uint8)
    out = []
    for t in range(stop + 1):
        out.append(grid[c:c + 5, c:c + 5].copy())
        if t != stop:
            target = grid[1:-1, 1:-1]
            neighbors = (grid[2:, 1:-1] + grid[:-2, 1:-1] +
                         grid[1:-1, 2:] + grid[1:-1, :-2])
            target[:] = table[target + 2 * neighbors]
    return np.asarray(out)


if __name__ == "__main__":
    bits = samples()
    for x, y in [(3, 0), (3, 1), (3, 2), (2, 1), (4, 1)]:
        row = bits[:, x, y]
        last = np.flatnonzero(row != row[-1])
        print((x, y), "".join(map(str, row[:35])),
              "last change", 1 + last[-1] if last.size else 0,
              "counts from 26", Counter(map(int, row[26:])))
    for y, start in enumerate([17, 22, 25]):
        assert bits[start - 1, 3, y] == 1 and not bits[start:, 3, y].any()
    assert bits[18, 2, 1] == 0 and bits[19:, 2, 1].all()
    assert np.array_equal(bits[327:653, 3, 2], bits[333:659, 3, 2])
