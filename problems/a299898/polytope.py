"""Certify the ftu growth polytope from the archived periodic quotient."""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import sys

from check import net


SCALE = 36


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    p, q, r = b
    return y*r-z*q, z*p-x*r, x*q-y*p


def difference(a, b):
    return tuple(u-v for u, v in zip(a, b))


def closed_walk_velocities(graph, radius):
    """Find exhibited closed quotient walks, retaining integral scaled velocities."""
    points = {(0, 0, 0): None}
    for seed in graph:
        frontier = {(seed, 0, 0, 0)}
        seen = frontier.copy()
        for length in range(1, radius+1):
            frontier = {
                (v, x+dx, y+dy, z+dz)
                for u, x, y, z in frontier
                for v, dx, dy, dz in graph[u]
            } - seen
            seen.update(frontier)
            for v, x, y, z in frontier:
                if v == seed and all(SCALE*j % length == 0 for j in (x, y, z)):
                    points.setdefault(tuple(SCALE*j // length for j in (x, y, z)),
                                      (seed, length, (x, y, z)))
    return points


def supporting_planes(points):
    """Enumerate the facets of a full-dimensional hull by exact integer arithmetic."""
    planes = set()
    for a, b, c in combinations(sorted(points), 3):
        normal = cross(difference(b, a), difference(c, a))
        divisor = gcd(*normal)
        if divisor == 0:
            continue
        normal = tuple(v // divisor for v in normal)
        bound = dot(normal, a)
        projections = [dot(normal, v) for v in points]
        if min(projections) == bound:
            normal = tuple(-v for v in normal)
            bound = -bound
        elif max(projections) != bound:
            continue
        planes.add((normal, bound))
    return sorted(planes)


def plane_witness(graph, normal, bound, scale):
    """Return a potential, or a closed walk violating the bound."""
    edges = [
        (u, v, (x, y, z), bound - scale*dot(normal, (x, y, z)))
        for u, neighbors in graph.items()
        for v, x, y, z in neighbors
    ]
    potential = dict.fromkeys(graph, 0)
    previous = {}
    for _ in graph:
        changed = None
        for u, v, shift, cost in edges:
            if potential[v] > potential[u]+cost:
                potential[v] = potential[u]+cost
                previous[v] = (u, shift)
                changed = v
        if changed is None:
            assert all(potential[v] - potential[u] <= cost for u, v, _, cost in edges)
            return potential, None

    vertex = changed
    for _ in graph:
        vertex = previous[vertex][0]
    start = vertex
    shifts = []
    while not shifts or vertex != start:
        vertex, shift = previous[vertex]
        shifts.append(shift)
    displacement = tuple(map(sum, zip(*shifts)))
    assert scale*dot(normal, displacement) > bound*len(shifts)
    return None, (start, len(shifts), displacement)


def growth_polytope(graph):
    initial = closed_walk_velocities(graph, 12)
    assert all(tuple(-v for v in p) in initial for p in initial)
    assert {(4, 0, 0), (0, 4, 0), (0, 0, 4)} <= initial.keys()
    velocities = {tuple(Fraction(v, SCALE) for v in p): walk for p, walk in initial.items()}
    while True:
        scale = lcm(*(v.denominator for p in velocities for v in p))
        points = {tuple(int(v*scale) for v in p): walk for p, walk in velocities.items()}
        planes = supporting_planes(points)
        witnesses = {}
        for normal, bound in planes:
            potential, missing = plane_witness(graph, normal, bound, scale)
            if missing is not None:
                _, length, displacement = missing
                velocities[tuple(Fraction(x, length) for x in displacement)] = missing
                break
            witnesses[normal, bound] = potential
        else:
            return scale, points, witnesses


def facet_triangles(points, normal, bound):
    face = sorted(p for p in points if dot(normal, p) == bound)
    if len(face) == 3:
        return [face]
    assert len(face) == 4
    for a, b in combinations(face, 2):
        c, d = (p for p in face if p != a and p != b)
        axis = difference(b, a)
        side_c = dot(normal, cross(axis, difference(c, a)))
        side_d = dot(normal, cross(axis, difference(d, a)))
        if side_c * side_d < 0:
            return [(a, b, c), (a, b, d)]
    raise ValueError("facet has no diagonal")


def main(path):
    graph = net(path)
    scale, points, witnesses = growth_polytope(graph)
    tetrahedra = [
        abs(dot(a, cross(b, c)))
        for normal, bound in witnesses
        for a, b, c in facet_triangles(points, normal, bound)
    ]
    volume = Fraction(sum(tetrahedra), 6*scale**3)
    shell_coefficient = 3 * len(graph) * volume
    assert shell_coefficient == Fraction(11, 7)
    print(f"Certified {len(witnesses)} facets from {len(points)} exhibited scaled velocities.")
    print(f"Volume: {volume}. Three times the volume times the quotient size: {shell_coefficient}.")


if __name__ == "__main__":
    main(sys.argv[1])
