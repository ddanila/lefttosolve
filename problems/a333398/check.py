"""Reproduce the greedy walk and audit each completed least-unused-step interval."""
import sys
from pathlib import Path


def step(rank):
    return -(rank // 2 + 1) if rank % 2 else rank // 2


def check(values):
    used, seen = set(), set()
    x = lo = hi = 0
    rank = intervals = 0
    for n, value in enumerate(values, 1):
        i = rank
        while step(i) in used or x + step(i) in seen:
            i += 1
        assert i <= 2 * (n - 1)
        dx = step(i)
        x += dx
        assert x == value and x not in seen and dx not in used
        seen.add(x)
        used.add(dx)
        lo, hi = min(lo, x), max(hi, x)
        if n > 1:
            # At the first use of d the preceding prefix still omits d.
            assert n - 1 <= deadline
        if i == rank:
            while step(rank) in used:
                rank += 1
            r = abs(step(rank))
            width = hi - lo + 1
            deadline = width + 2 * (width + 2) * r**2 + 1
            intervals += 1
    print(len(seen), 'positions,', intervals, 'frontier updates, next missing step', step(rank))
    print('position range', lo, hi, 'first missing positive position',
          next(t for t in range(1, hi+2) if t not in seen))


if __name__ == '__main__':
    rows = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert [int(i) for i, _ in rows] == list(range(1, len(rows)+1))
    check([int(x) for _, x in rows])
