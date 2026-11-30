"""Check every disjoint noncrossing diameter pair at order 151."""

from bisect import bisect_left
from cmath import exp, phase
from functools import cache
from itertools import combinations
from math import pi

from check_order151_blockers import PI, Interval, Q, check, trig

ORDER = 151
BLOCKERS = {
    (23, 27, 53): (8, 103),
    (23, 121, 147): (2, 32),
    (26, 30, 53): (3, 93),
    (26, 124, 147): (2, 35),
}


def verify():
    n = ORDER
    step = 2 * pi / n
    vertices = [exp(1j * k * step) for k in range(n)]

    def marks(gap):
        # Indices count half-steps from the first diameter endpoint.
        indices = {2 * k for k in range(n) if k != gap}
        indices.update((n + 2 * (k - gap)) % (2 * n) for k in range(n) if k != 0)
        indices.update((0, n))
        return sorted(indices)

    grids = [marks(gap) for gap in range(n)]
    exact_vertices = []
    rotations = []
    for k in range(2 * n):
        angle = PI * Interval(Q(k, n))
        point = trig(angle, 0), trig(angle, 1)
        rotations.append(point)
        if k % 2 == 0:
            exact_vertices.append(point)
    two = Interval(2)

    @cache
    def exact_circle(i, j):
        x1, y1 = exact_vertices[i]
        x2, y2 = exact_vertices[j]
        x, y = (x1 + x2) / two, (y1 + y2) / two
        a, b = x1 - x, y1 - y
        return x, y, a, b, a * a + b * b, x * x + y * y

    def exact_mark(circle, index):
        x, y, a, b, _, _ = circle
        u, v = rotations[index]
        return x + a * u - b * v, y + a * v + b * u

    def mark(normal, center, point, indices, threshold):
        # Floating point only selects a proposed witness.
        offset = (phase(normal / point) * 2 / step) % (2 * n)
        k = bisect_left(indices, offset)
        return next(
            (
                idx
                for idx in (indices[k % len(indices)], indices[k - 1])
                if (normal.conjugate() * (center + point * exp(0.5j * step * idx))).real
                > threshold + 1e-10
            ),
            None,
        )

    data = []
    for a, b in combinations(range(1, n), 2):
        center = (vertices[a] + vertices[b]) / 2
        data.append((a, b, center, vertices[a] - center, grids[b - a]))
    examined = nonintersecting = grid = 0
    survivors = []
    for j in range(1, (n + 1) // 2):
        c = (1 + vertices[j]) / 2
        p = 1 - c
        first = exact_circle(0, j)
        for a, b, d, q, m in data:
            # Shared endpoints and crossing chords are excluded geometrically.
            if j in (a, b) or ((a < j) != (b < j)):
                continue
            examined += 1
            delta = d - c
            distance2 = abs(delta) ** 2
            r2, s2 = abs(p) ** 2, abs(q) ** 2
            projection = (distance2 + r2 - s2) / 2
            height2 = r2 * distance2 - projection * projection
            second = exact_circle(a, b)
            x, y, _, _, rr, cc = first
            u, v, _, _, ss, dd = second
            dx, dy = u - x, v - y
            if height2 < -1e-10:
                norm = dx * dx + dy * dy
                exact_projection = (norm + rr - ss) / two
                assert (rr * norm - exact_projection * exact_projection).hi < 0, (
                    j,
                    a,
                    b,
                )
                nonintersecting += 1
                continue
            bound = (abs(d) ** 2 - abs(c) ** 2 + r2 - s2) / 2
            for center, point, inds, exact in (
                (c, p, grids[j], first),
                (d, q, m, second),
            ):
                positive = mark(delta, center, point, inds, bound)
                negative = mark(-delta, center, point, inds, -bound)
                if positive is None or negative is None:
                    continue
                px, py = exact_mark(exact, positive)
                nx, ny = exact_mark(exact, negative)
                threshold = dd - cc
                assert (dx * px + dy * py - threshold).lo > 0, (j, a, b, positive)
                assert (dx * nx + dy * ny - threshold).hi < 0, (j, a, b, negative)
                grid += 1
                break
            else:
                check(j, a, b, BLOCKERS[j, a, b])
                survivors.append((j, a, b))
        if j % 5 == 0:
            print("Checked primary endpoint through", j, flush=True)
    print(examined, nonintersecting, grid, len(survivors))
    assert set(survivors) == BLOCKERS.keys()
    assert examined == nonintersecting + grid + len(survivors) == 551300


if __name__ == "__main__":
    verify()
