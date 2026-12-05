"""Verify the twenty proposed lattice-disk minima by exact integer arithmetic."""

CASES = (
    (332, 489, 496), (374, 0, 1), (408, 225, 500), (438, 0, 1),
    (484, 248, 498), (522, 0, 1), (560, 491, 497), (608, 0, 125),
    (648, 492, 492), (698, 0, 484), (740, 492, 499), (794, 0, 1),
    (846, 125, 500), (894, 0, 1), (952, 493, 495), (1006, 0, 1),
    (1060, 494, 497), (1124, 0, 83), (1184, 443, 495), (1248, 0, 365),
)


def window(diameter):
    half = diameter // 2
    return [(x, y) for x in range(-half, half + 2) for y in range(-half, half + 2)]


def covered_at_vertices(diameter, points, denominator, vertices):
    radius = diameter * denominator // 2
    assert 2 * radius == diameter * denominator
    return sum(
        all((x * denominator - u) ** 2 + (y * denominator - v) ** 2 <= radius ** 2
            for u, v in vertices)
        for x, y in points
    )


def lower_bound(diameter, target, points):
    denominator = 1 << 16
    near = denominator // 128
    corner = near // 4
    near_polygons = (
        ((0, 0), (0, near), (corner, near)),
        ((0, 0), (corner, near), (near, near)),
    )
    near_certified = all(
        covered_at_vertices(diameter, points, denominator, vertices) >= target
        for vertices in near_polygons
    )
    stack = [(0, 0, denominator // 2)]
    checked = 0
    while stack:
        x, y, width = stack.pop()
        if x > y or (near_certified and y + width <= near):
            continue
        checked += 1
        right, top = x + width, y + width
        vertices = [(x, y), (x, top), (right, top)]
        if x < y:
            vertices.append((right, y))
        if covered_at_vertices(diameter, points, denominator, vertices) >= target:
            continue
        assert width > 1, (diameter, x, y)
        half = width // 2
        stack.extend((x + dx, y + dy, half) for dx in (0, half) for dy in (0, half))
    return checked


def main():
    for diameter, (target, x, y) in enumerate(CASES, 21):
        points = window(diameter)
        assert 0 <= x <= y <= 500
        assert covered_at_vertices(diameter, points, 1000, [(x, y)]) == target
        cells = lower_bound(diameter, target, points)
        print(f"{diameter}: exact minimum {target}, {cells} subdivision cells checked")


if __name__ == "__main__":
    main()
