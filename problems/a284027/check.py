"""Direct Cartesian time evolution for the A284027 time window."""
from collections import Counter
import numpy as np

def samples(stop=658):
    size = 2 * stop + 3
    c = stop + 1
    grid = np.zeros((size, size), dtype=np.uint8)
    grid[c, c] = 1
    table = np.array([(782 >> i) & 1 for i in range(10)], dtype=np.uint8)
    out = []
    for t in range(stop + 1):
        out.append(int(grid[c + 2, c + 1]))
        if t != stop:
            target = grid[1:-1, 1:-1]
            neighbors = (grid[2:, 1:-1] + grid[:-2, 1:-1] +
                         grid[1:-1, 2:] + grid[1:-1, :-2])
            target[:] = table[target + 2 * neighbors]
    return out


if __name__ == "__main__":
    bits = samples()
    print("first 34 samples", "".join(map(str, bits[:34])))
    print("19..658", Counter(bits[19:]))
    assert bits[18] == 0 and bits[19:] == [1] * 640
    print("327..658", Counter(bits[327:]))
    assert all(bits[t + 6] == bits[t] for t in range(327, 653))
