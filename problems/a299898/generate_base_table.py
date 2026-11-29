"""Generate the packed representative distances for the ftu proof."""

from collections import defaultdict
from itertools import product
import sys

from check import net
from clamped_distances import translation
from distance_bounds import lift_distances
from polytope import facet_triangles, growth_polytope


def build_table(archive):
    graph = net(archive)
    _, points, facets = growth_polytope(graph)
    representatives = {
        translation([points[p][2] for p in face], mask)
        for normal, bound in facets
        for face in facet_triangles(points, normal, bound)
        for mask in product(range(2), repeat=3)
    }
    distances = lift_distances(graph, representatives)
    assert set(graph) == set(range(1, 73))
    assert max(distances.values()) < 256
    return {
        point: int.from_bytes(bytes(distances[u, *point] for u in range(1, 73)), "little")
        for point in sorted(representatives)
    }


def main(archive):
    rows = defaultdict(list)
    for (x, y, z), packed in build_table(archive).items():
        rows[x].append(f"({y}, {z}, 0x{packed:x})")
    for x, entries in sorted(rows.items()):
        print(f"  | {x} => [" + ",\n      ".join(entries) + "]")
    print("  | _ => []")


if __name__ == "__main__":
    main(sys.argv[1])
