"""Compare sampled ftu distances with corrections from the three ray supports."""

from collections import Counter
from itertools import combinations, product
import sys

from check import NUMERATOR, denominator, net
from distance_bounds import lift_distances
from polytope import dot, facet_triangles, growth_polytope


def translation(vectors, coordinates):
    return tuple(dot(axis, coordinates) for axis in zip(*vectors))


def samples_in_cone(normal, vectors, maximum):
    for coords in product(range(maximum+1), repeat=3):
        point = translation(vectors, coords)
        representative = translation(vectors, [int(k > 0) for k in coords])
        yield point, representative, dot(normal, point) - dot(normal, representative)


def multiply(a, b):
    result = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def period_product(periods):
    result = [1]
    for length in periods:
        result = multiply(result, [1] + [0]*(length-1) + [-1])
    return result


def check_generating_function(graph, cones, distances):
    faces = {
        tuple(sorted(face))
        for cone in cones
        for dimension in range(4)
        for face in combinations(cone, dimension)
    }
    periods = Counter()
    for face in faces:
        periods |= Counter(length for length, _ in face)
    common = period_product(periods.elements())
    numerator = [0]
    for face in faces:
        used = Counter(length for length, _ in face)
        factor = period_product((periods - used).elements())
        representative = tuple(sum(delta[i] for _, delta in face) for i in range(3))
        for u in graph:
            distance = distances[u, *representative]
            numerator.extend([0] * (distance+len(factor)-len(numerator)))
            for i, coefficient in enumerate(factor):
                numerator[distance+i] += coefficient
    left = multiply(numerator, denominator())
    right = multiply(NUMERATOR, common)
    assert all(
        (left[n] if n < len(left) else 0) == (right[n] if n < len(right) else 0)
        for n in range(max(len(left), len(right)))
    )
    print(f"The candidate distance table gives the published generating function over {len(faces)} open cones.")


def main(archive, maximum):
    graph = net(archive)
    _, points, facets = growth_polytope(graph)
    cones = [
        (normal, [(points[p][1], points[p][2]) for p in face])
        for normal, bound in facets for face in facet_triangles(points, normal, bound)
    ]
    samples = {
        sample for normal, cone in cones
        for sample in samples_in_cone(normal, [delta for _, delta in cone], maximum)
    }
    cells = {p for p, _, _ in samples}
    assert all(q in cells for _, q, _ in samples)
    distances = lift_distances(graph, cells)
    for point, representative, offset in samples:
        for u in graph:
            assert distances[u, *point] == distances[u, *representative] + offset, (
                u, point, representative
            )
    print(f"Support-only corrections match all {len(distances)} sampled distances.")
    check_generating_function(graph, [cone for _, cone in cones], distances)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 3)
