"""Verify the geometric conditions for one reflection branch with mpmath intervals.

Run with uv run --no-project --with mpmath python problems/mo-244604/check_reflection.py.
The check does not bound the algebraic degrees of the coordinates.
"""

from itertools import combinations

from mpmath import iv

iv.dps = 35
interval = iv.mpf
REFLECTION = (1, 0, 5, 4, 3, 2, 7, 6, 11, 12, 13, 8, 9, 10)
VERTICES = range(14)
EDGES = {tuple(sorted((i, (i + 1) % 14))) for i in VERTICES}
EDGES |= {tuple(sorted((i, (i + 5) % 14))) for i in range(0, 14, 2)}


def unit_circle_intersection(first, second, sign):
    x, y = first
    u, v = second
    distance_squared = (u - x)**2 + (v - y)**2
    assert 0 < distance_squared < 4
    scale = sign * iv.sqrt(1 - distance_squared / 4) / iv.sqrt(distance_squared)
    return (x + u) / 2 - scale * (v - y), (y + v) / 2 + scale * (u - x)


def drawing(s):
    t = iv.sqrt(1 - s**2)
    height = t + iv.sqrt(2 * s - s**2)
    half = interval(1) / 2
    h, k = interval(3) / 5, interval(4) / 5
    p9 = unit_circle_intersection((-half, height), (-half - h, 2 * t - k), 1)
    p10 = unit_circle_intersection((-half, interval(0)), p9, -1)
    representatives = {
        0: (half, interval(0)),
        2: (s - half, t),
        3: (half, height),
        6: (half, 2 * t),
        8: (p9[0] + h, p9[1] + k),
        9: p9,
        10: p10,
    }
    for i, (x, y) in tuple(representatives.items()):
        representatives[REFLECTION[i]] = (-x, y)
    return representatives


def squared_distance(first, second):
    return sum((a - b)**2 for a, b in zip(first, second))


def closure(s):
    points = drawing(interval(s))
    return squared_distance(points[8], points[13]) - 1


def main():
    lower, upper = '0.06892347436', '0.06892347438'
    assert closure(lower) < 0 < closure(upper)
    points = drawing(interval([lower, upper]))
    margin = interval('0.00001')
    for i, j in combinations(VERTICES, 2):
        distance_squared = squared_distance(points[i], points[j])
        assert distance_squared > margin, (i, j)
        if (i, j) not in EDGES:
            assert abs(distance_squared - 1) > margin, (i, j)

    for i, j in EDGES:
        dx, dy = (b - a for a, b in zip(points[i], points[j]))
        length_squared = dx**2 + dy**2
        for k in set(VERTICES) - {i, j}:
            hx, hy = (b - a for a, b in zip(points[i], points[k]))
            cross = dx * hy - dy * hx
            dot = dx * hx + dy * hy
            assert (
                abs(cross) > margin
                or dot < -margin
                or dot > length_squared + margin
            ), (i, j, k)
    print('Verified closure sign change, 91 pair separations, 70 nonedges and 252 segment exclusions.')


if __name__ == '__main__':
    main()
