"""Generate one index-and-mask witness for each ftu face representative."""

from collections import defaultdict
from itertools import product
import sys

from check import net
from clamped_distances import translation
from generate_cone_hints import problem_cells


def main(archive):
    cones, _, _ = problem_cells(net(archive))
    representatives = {}
    for i, rays in enumerate(cones):
        for j, mask in enumerate(product(range(2), repeat=3)):
            representatives.setdefault(translation(rays, mask), (i, j))
    assert len(representatives) == 297
    planes = defaultdict(list)
    for (x, y, z), (cone, mask) in sorted(representatives.items()):
        planes[x].append(f"({y}, {z}, {cone}, {mask})")
    assert set(planes) == set(range(-6, 7))
    for x, rows in sorted(planes.items()):
        chunks = [", ".join(rows[i:i+5]) for i in range(0, len(rows), 5)]
        print(f"  | {x} => [" + ",\n      ".join(chunks) + "]")
    print("  | _ => []")


if __name__ == "__main__":
    main(sys.argv[1])
