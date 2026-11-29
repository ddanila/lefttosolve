"""Check the cone reduction bounds by the elimination used in Eliminate.lean."""

from itertools import product
import sys

from check import net
from polytope import dot, facet_triangles, growth_polytope
from verify_distances import UNITS, dual_basis


def refutes(rows):
    for i in range(3):
        positive = [r for r in rows if r[i] > 0]
        negative = [r for r in rows if r[i] < 0]
        rows = [r for r in rows if r[i] == 0]
        rows.extend(
            tuple(-q[i]*a + p[i]*b for a, b in zip(p, q))
            for p in positive for q in negative
        )
    return any(r[:3] == (0, 0, 0) and r[3] < 0 for r in rows)


def violations(cones, shifts):
    bases = [(rays, dual_basis(rays)) for rays in cones]
    source = [(*unit, 0) for unit in UNITS]
    for rays, (other, dual) in product(cones, bases):
        transformed = [tuple(dot(row, ray) for ray in rays) for row in dual]
        shared = {i: other.index(ray) for i, ray in enumerate(rays) if ray in other}
        for shift in shifts:
            offsets = [dot(row, shift) for row in dual]
            target = [(*row, off) for row, off in zip(transformed, offsets)]
            for i, unit in enumerate(UNITS):
                rows = source + target + [(*unit, -4)]
                if i in shared:
                    j = shared[i]
                    rows.append(tuple(-x for x in transformed[j]) + (1-offsets[j],))
                yield tuple(rows)


def main(archive):
    graph = net(archive)
    _, points, facets = growth_polytope(graph)
    cones = [
        tuple(points[p][2] for p in face)
        for normal, bound in facets for face in facet_triangles(points, normal, bound)
    ]
    shifts = {edge[1:] for neighbors in graph.values() for edge in neighbors}
    checked = set()
    count = 0
    for rows in violations(cones, shifts):
        count += 1
        if rows not in checked:
            assert refutes(rows), rows
            checked.add(rows)
    print(f"Refuted all {count} violation cases ({len(checked)} distinct systems).")


if __name__ == "__main__":
    main(sys.argv[1])
