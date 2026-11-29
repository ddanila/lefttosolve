"""Verify the candidate ftu distance function by a finite Bellman check."""

from itertools import combinations, product
import sys

from check import net
from clamped_distances import check_generating_function, translation
from distance_bounds import SEED, lift_distances
from polytope import cross, dot, facet_triangles, growth_polytope


UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def dual_basis(rays):
    a, b, c = rays
    rows = (cross(b, c), cross(c, a), cross(a, b))
    determinant = dot(a, rows[0])
    assert abs(determinant) == 1
    return tuple(tuple(x*determinant for x in row) for row in rows)


def intersection_vertices(rows, offsets, bases):
    """Enumerate vertices of rows · x + offsets ≥ 0 as integer ratios."""
    for i, j, k, a, b, c, determinant in bases:
        numerator = tuple(
            -(offsets[i]*x + offsets[j]*y + offsets[k]*z)
            for x, y, z in zip(a, b, c)
        )
        if all(dot(row, numerator) + shift*determinant >= 0
               for row, shift in zip(rows, offsets)):
            yield numerator, determinant


def row_bases(rows):
    for i, j, k in combinations(range(len(rows)), 3):
        a, b, c = rows[i], rows[j], rows[k]
        cross_bc = cross(b, c)
        determinant = dot(a, cross_bc)
        if determinant == 0:
            continue
        sign = 1 if determinant > 0 else -1
        dual = tuple(tuple(sign*x for x in v) for v in (cross_bc, cross(c, a), cross(a, b)))
        yield i, j, k, *dual, abs(determinant)


def reduction_caps(cones, shifts):
    """Find a point past which removing one ray preserves every edge difference."""
    caps = []
    for rays, _, _ in cones:
        cap = [1, 1, 1]
        for other, dual, _ in cones:
            shared = {i: other.index(ray) for i, ray in enumerate(rays) if ray in other}
            transformed = tuple(tuple(dot(row, ray) for ray in rays) for row in dual)
            rows = UNITS + transformed
            bases = list(row_bases(rows))
            for shift in shifts:
                offsets = (0, 0, 0) + tuple(dot(row, shift) for row in dual)
                for vertex, denominator in intersection_vertices(rows, offsets, bases):
                    for i in range(3):
                        value = vertex[i]
                        if i in shared:
                            j = shared[i]
                            value -= dot(transformed[j], vertex) + offsets[j+3]*denominator
                            cap[i] = max(cap[i], value // denominator + 1)
                        else:
                            cap[i] = max(cap[i], value // denominator)
        caps.append(cap)
    return caps


def main(path):
    graph = net(path)
    _, points, facets = growth_polytope(graph)
    walk_cones = [
        tuple((points[p][1], points[p][2]) for p in face)
        for normal, bound in facets for face in facet_triangles(points, normal, bound)
    ]
    cones = []
    for cone in walk_cones:
        periods, rays = zip(*cone)
        cones.append((rays, dual_basis(rays), periods))
    shifts = sorted({(x, y, z) for edges in graph.values() for _, x, y, z in edges})
    caps = reduction_caps(cones, shifts)
    print(f"Largest coordinate needed by the finite recurrence check: {max(map(max, caps))}.",
          flush=True)

    representatives = {
        translation(rays, coords)
        for rays, _, _ in cones for coords in product(range(2), repeat=3)
    }
    distances = lift_distances(graph, representatives)
    check_generating_function(graph, walk_cones, distances)

    vertices = sorted(graph)
    index = {u: i for i, u in enumerate(vertices)}
    offsets_by_vertex = [
        [(index[v], (x, y, z)) for v, x, y, z in graph[u]] for u in vertices
    ]
    representative_vectors = {
        p: tuple(distances[u, *p] for u in vertices) for p in representatives
    }
    cells = {
        translation(rays, coords)
        for (rays, _, _), cap in zip(cones, caps)
        for coords in product(*(range(k+1) for k in cap))
    }
    vectors = {}
    for cell in cells | {plus(cell, shift) for cell in cells for shift in shifts}:
        for rays, dual, periods in cones:
            coords = tuple(dot(row, cell) for row in dual)
            if min(coords) >= 0:
                mask = tuple(int(k > 0) for k in coords)
                base = representative_vectors[translation(rays, mask)]
                gauge_difference = dot(periods, coords) - dot(periods, mask)
                vectors[cell] = tuple(d + gauge_difference for d in base)
                break
        else:
            raise ValueError(f"no cone contains {cell}")
    zero = (0, 0, 0)
    for cell in cells:
        neighbors = {s: vectors[plus(cell, s)] for s in shifts}
        for i, d in enumerate(vectors[cell]):
            if cell == zero and vertices[i] == SEED:
                assert d == 0
            else:
                assert d > 0 and d == 1 + min(neighbors[s][j] for j, s in offsets_by_vertex[i]), (
                    vertices[i], cell, d
                )
    print(f"Verified the distance recurrence on all {len(cells)*len(graph)} reduced vertices.")


if __name__ == "__main__":
    main(sys.argv[1])
