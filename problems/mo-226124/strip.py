"""Explore the two-cut family in Strip.lean with finite height tables.

Use scripts/capped.sh python3 problems/mo-226124/strip.py 3.
Only downward-closed fringes reachable by moves are needed in this search.
"""
from collections import deque
from functools import cache
from itertools import product
import sys

CELLS = tuple(product(range(3), repeat=2))


def moves(cols, heights):
    for (x, y), height in zip(cols, heights):
        for h in range(height):
            yield h, tuple(min(t, h) if x <= a and y <= b else t
                           for (a, b), t in zip(cols, heights))


@cache
def cutoff(off):
    """Unique losing positive axial height for these finite off-axis columns.

    A bite at height h can force a loss at its child's cutoff only when
    that cutoff exceeds h. The first unprotected height is losing and
    every larger one can cut the axis back to it.
    """
    k, side = off[0], off[1:]
    return table(k, side)[0]


@cache
def children(side):
    return tuple(moves(CELLS[2:], side))


@cache
def table(k, side):
    # The second value is a bitset of axial heights protected by second
    # column moves. Increasing its height adds just one new possible move.
    rays = 0
    if k:
        shorter = trimmed(k-1, side)
        value, rays = table(k-1, shorter[1:])
        if value > k-1:
            rays |= 1 << value
    blocked = rays | 1
    for h, sub in children(side):
        value = table(k, sub)[0]
        if value > h:
            blocked |= 1 << value
    return (blocked ^ (blocked+1)).bit_length()-1, rays


@cache
def direct(board):
    """Independent finite minimax, excluding the poison move."""
    return any(child[0] and not direct(child) for _, child in moves(CELLS, board))


def check():
    for tail in product(range(3), repeat=8):
        if any(tail[i] < tail[j] for i, (x, y) in enumerate(CELLS[1:])
               for j, (a, b) in enumerate(CELLS[1:]) if x <= a and y <= b):
            continue
        for n in range(1, 6):
            board = (n,) + tuple(min(n, v) for v in tail)
            assert direct(board) == (n != cutoff(tail))
            if tail[0] == 2:
                for k in range(3):
                    off = trimmed(k, tail[1:])
                    assert direct((n,) + tuple(min(n, v) for v in off)) == (n != cutoff(off))


def fringe(a, b):
    return tuple(min(a, b) if i and j == 2 else a if i else b
                 for i, j in CELLS[2:])


def trimmed(k, side):
    # The second-column bite also truncates every column above it.
    return (k,) + tuple(min(h, k) if j else h for (_, j), h in zip(CELLS[2:], side))


def solve(start, report=None):
    reachable = {start}
    todo = [start]
    while todo:
        for _, child in children(todo.pop()):
            if child not in reachable:
                reachable.add(child)
                todo.append(child)
    order = sorted(reachable, key=sum)
    B = sum(start) + 1
    high = max(start)
    earlier = {}
    seen = {}
    history = deque(maxlen=B)
    pending = deque([0] * (B+1))
    prefix = 0
    n = 0
    while True:
        n += 1
        for index, side in enumerate(order):
            # One cutoff per second-column height. A cutoff n+t at height
            # n makes exactly the gap-t entry of row n+t losing.
            t = cutoff(trimmed(n, side)) - n
            assert t <= B
            if t == 0:
                assert side not in earlier
                earlier[side] = n
                prefix |= 1 << index
            if t >= 0:
                pending[t] |= 1 << (index*(B+1) + t)
        history.append((prefix, pending.popleft()))
        pending.append(0)
        # Start only when all B rows use positive second-column heights.
        if n < high + 2*B:
            continue
        key = tuple(history)
        if key in seen:
            break
        seen[key] = n
    winning = {}
    for side in order:
        winning[side] = side in earlier or any(
            not winning[child] for _, child in children(side))
    if report:
        a, b = report
        print('Losing pairs inside the rectangle:', [
            (i, j) for i in range(a+1) for j in range(b+1)
            if not winning[fringe(i, j)]])
        for (x, y), height in zip(CELLS[2:], start):
            for z in range(height):
                sub = tuple(min(v, z) if i >= x and j >= y else v
                            for (i, j), v in zip(CELLS[2:], start))
                if not winning[sub]:
                    print('Winning bite:', (x, y, z))
    return winning[start], seen[key], n, earlier.get(start)


if __name__ == '__main__':
    check()
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    pairs = [(bound, int(sys.argv[2]))] if len(sys.argv) > 2 else product(range(bound+1), repeat=2)
    for a, b in pairs:
        w, first, last, loss = solve(fringe(a, b), (a, b) if len(sys.argv) > 2 else None)
        print(a, b, 'W' if w else 'P', first, last, loss, flush=True)
