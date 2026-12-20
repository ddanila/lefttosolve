"""Combine disjoint fixed.cpp shards and independently check the extremal seeds."""
import sys
from math import gcd
from pathlib import Path


def replay(a, d, offset):
    """Reference implementation using the raw numerator and prefix LCM."""
    u, v, L, prev = a, d, d, 0
    assert 1 <= u <= v and gcd(u, v) == 1
    counts = [0]*5
    for i in range(21):
        scale = 1 << (1 << (offset+i))
        if u == 1:
            return 'unit', counts
        if 2*v >= 3*u*scale:
            return 'high', counts
        if 2*(v+u) <= u*scale:
            return 'low', counts
        b, rem = divmod(v, u)
        b += 1 + (2*rem >= u)
        w = b*u-v
        assert u < 2*w <= 3*u
        g = gcd(w, b*b)
        x, y = w//g, b*v//g
        f = gcd(b, L)
        newL = L//f*b
        assert newL % y == 0 and f*f % g == 0
        counts[0] += 1
        counts[1] += g > 1
        counts[2] += y % v != 0
        counts[3] += newL//y > L//v
        counts[4] += (x-u)*prev < 0
        prev, u, v, L = x-u, x, y, newL
    raise AssertionError('unresolved seed')


def totients(n):
    phi = list(range(n+1))
    for p in range(2, n+1):
        if phi[p] == p:
            for j in range(p, n+1, p):
                phi[j] -= phi[j]//p
    return phi


def combine(limit, files):
    phi = totients(limit)
    totals = [[0]*9 for _ in range(5)]
    peaks = [(0, 0, 0)]*5
    for first, name in enumerate(files, 1):
        lines = Path(name).read_text().splitlines()
        assert len(lines) == 7
        seeds = sum(phi[first::len(files)])
        assert lines[0] == f'seeds {seeds}'
        for j, line in enumerate(lines[2:]):
            scale, *fields, depth, witness = line.split()
            nums = list(map(int, fields))
            assert int(scale) == j and len(nums) == 9
            assert sum(nums[:3]) == seeds and nums[3] == 0
            totals[j] = [x+y for x, y in zip(totals[j], nums)]
            if int(depth):
                u, v = map(int, witness.split('/'))
                assert first <= v <= limit and (v-first) % len(files) == 0
                assert replay(u, v, j)[1][0] == int(depth)
                peaks[j] = max(peaks[j], (int(depth), u, v))
    return sum(phi), totals, peaks


if __name__ == '__main__':
    assert len(sys.argv) >= 3
    count, stats, peaks = combine(int(sys.argv[1]), sys.argv[2:])
    print('seeds', count)
    for i, (row, peak) in enumerate(zip(stats, peaks)):
        print(i, *row, *peak)
