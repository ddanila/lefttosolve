"""Independent exact check by variable elimination, using all board orientations."""
from functools import lru_cache
from itertools import combinations
from math import gcd

import numpy as np


def check(n, record, order, rates):
    size = n*n
    stop = max(2, size//5 + 1)  # divisor 1 has zero centroid on any board
    parity = 2 if n % 2 == 0 else 0
    labels = set(range(1, size+1))
    axis = np.arange(1-n, n, 2, dtype=np.int64)
    x, y = np.repeat(axis, n), np.tile(axis, n)
    radii = x*x+y*y
    prices = np.array([rates[r] for r in radii], dtype=np.int64)
    multiples = {d: tuple(range(d, size+1, d)) for d in range(1, size//2+1)}
    # Recover totients from sum_{d|m} phi(d) = m.
    phi = {}
    for d in multiples:
        phi[d] = d-sum(v for i,v in phi.items() if not d % i)
    factors = []
    for i in labels:
        w = sum(phi[d]*len(m) for d,m in multiples.items() if i in m)
        factors.append(((i,), w*radii-prices))
    upper = int(prices.sum())
    for d, group in multiples.items():
        if d < stop:
            upper -= parity*phi[d]*(len(group) % 2)
            continue
        sx, sy = 0, 0
        for j in range(len(group)):
            shape = (size,)+(1,)*j
            sx, sy = sx+x.reshape(shape), sy+y.reshape(shape)
        factors.append((group, -phi[d]*(sx*sx+sy*sy)))

    # Maximize on arbitrary maps, allowing collisions. The losses stored at
    # elimination time telescope for ANY assignment of seats to the labels.
    free = sorted(i for i in labels if not any(i in multiples[d] for d in range(2, size//2+1)))
    assert len(order) + len(free) == size
    assert set(order).isdisjoint(free) and sorted(order+free) == sorted(labels)
    losses = {}
    for i in reversed(order+free):
        incident = [(s,t) for s,t in factors if i in s]
        factors = [(s,t) for s,t in factors if i not in s]
        group = sorted(set().union(*(s for s,_ in incident)))
        assert len(group) <= 4
        value = sum(t.reshape(tuple(size if j in s else 1 for j in group))
                    for s,t in incident)
        idx = group.index(i)
        group.pop(idx)
        best = value.max(axis=idx)
        losses[i] = tuple(group), best[..., None]-np.moveaxis(value, idx, -1)
        if group:
            factors.append((tuple(group), best))
        else:
            upper += int(best)
    assert not factors
    budget = upper-4*record
    print(n, "budget", budget, flush=True)
    assert budget >= 0
    # All labels in free have the same seat cost and no remaining factors.
    assert all(not losses[i][0] and np.array_equal(losses[i][1], losses[1][1]) for i in free)
    close = {i: [] for i in order}
    for d in range(2, stop):
        close[max(multiples[d], key=order.index)].append(d)

    @lru_cache(None)
    def choices(i, neighbors):
        row = losses[i][1][neighbors]
        return sorted((int(row[j]), int(j), 1 << int(j)) for j in np.flatnonzero(row <= budget))

    px, py = x.tolist(), y.tolist()
    pos = {}
    def visit(depth, used, left):
        if depth == len(order):
            remaining = [j for j in range(size) if not used & (1 << j)]
            if sum(int(losses[1][1][j]) for j in remaining) > left:
                return 0
            board = dict(pos)
            board.update(zip(free, remaining, strict=True))
            assert sorted(board.values()) == list(range(size))
            score = sum(gcd(i,j)*((px[a]-px[b])**2+(py[a]-py[b])**2)
                        for (i,a),(j,b) in combinations(board.items(), 2))
            if score != 4*record:
                raise ValueError((score, board))
            return 1
        i = order[depth]
        total = 0
        for loss, seat, mask in choices(i, tuple(pos[j] for j in losses[i][0])):
            if loss > left:
                break
            if used & mask:
                continue
            pos[i] = seat
            rest = left-loss
            for d in close[i]:
                m = multiples[d]
                norm = sum(px[pos[j]] for j in m)**2+sum(py[pos[j]] for j in m)**2
                rest -= phi[d]*(norm-parity*(len(m) % 2))
            if rest >= 0:
                total += visit(depth+1, used | mask, rest)
        return total

    count = visit(0, 0, budget)
    assert count > 0
    print("Maximum", record, "arrangements modulo free labels:", count, flush=True)
    return count


if __name__ == '__main__':
    order = [12, 24, 36, 8, 16, 32, 9, 18, 27, 30, 20, 10, 15, 6, 14, 28,
             4, 33, 22, 11, 3, 21, 35, 7, 25, 5, 34, 17, 26, 13, 2]
    count = check(6, 21350, order, {2:0, 10:288, 18:816, 26:1440, 34:2192, 50:4048})
    assert count == 64
    order = [24, 12, 6, 18, 9, 8, 16, 20, 10, 4, 15, 25, 5, 21, 14, 7, 3, 22, 11, 2]
    count = check(5, 6149, order, {0:0, 4:100, 8:200, 16:560, 20:764, 32:1560})
    assert count == 96
    check(4, 1392, [12, 4, 8, 16, 6, 5, 10, 15, 3, 9, 7, 14, 2],
          {2:0, 10:192, 18:496})
    check(3, 180, [6, 3, 9, 2, 4, 8], {0:0, 4:36, 8:88})
    check(2, 10, [2, 4], {2:0})
