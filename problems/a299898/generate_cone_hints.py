"""Generate checked-search hints for reduced cells and their neighbors."""

from collections import defaultdict
from itertools import product
import sys

from check import net
from clamped_distances import translation
from polytope import dot, facet_triangles, growth_polytope
from verify_distances import dual_basis


def problem_cells(graph):
    _, points, facets = growth_polytope(graph)
    cones = [
        tuple(points[p][2] for p in face)
        for normal, bound in facets for face in facet_triangles(points, normal, bound)
    ]
    cells = {translation(rays, coords) for rays in cones for coords in product(range(4), repeat=3)}
    shifts = {edge[1:] for neighbors in graph.values() for edge in neighbors}
    needed = {
        tuple(x+y for x, y in zip(cell, shift)) for cell in cells for shift in shifts
    }
    return cones, cells, needed


def main(archive):
    cones, _, needed = problem_cells(net(archive))
    bases = list(map(dual_basis, cones))
    ly, hy = min(v[1] for v in needed), max(v[1] for v in needed)
    lz, hz = min(v[2] for v in needed), max(v[2] for v in needed)
    width = hz-lz+1
    planes = defaultdict(int)
    for x, y, z in sorted(needed):
        index = next(i for i, dual in enumerate(bases) if all(dot(row, (x, y, z)) >= 0 for row in dual))
        planes[x] |= (index+1) << (8*((y-ly)*width+z-lz))
    print("def hintPlane : ℤ → ℕ")
    for x, bits in sorted(planes.items()):
        print(f"  | {x} => 0x{bits:x}")
    print("  | _ => 0\n")
    print("def coneHint (z : Vec) : ℕ :=")
    print(f"  if {ly} ≤ z.y ∧ z.y ≤ {hy} ∧ {lz} ≤ z.z ∧ z.z ≤ {hz} then")
    print(f"    (hintPlane z.x >>> (8 * ((z.y-({ly})).toNat * {width} + (z.z-({lz})).toNat))) % 256")
    print("  else 0")


if __name__ == "__main__":
    main(sys.argv[1])
