"""Generate bitmaps for the distinct reduced cells, grouped by x coordinate."""

from collections import defaultdict
import sys

from check import net
from generate_cone_hints import problem_cells


def main(archive):
    _, cells, _ = problem_cells(net(archive))
    assert len(cells) == 4123
    planes = defaultdict(int)
    for x, y, z in cells:
        assert -22 <= y <= 16 and -19 <= z <= 28
        planes[x] |= 1 << ((y+22)*48+z+19)
    for x, mask in sorted(planes.items()):
        print(f"  | {x} => 0x{mask:x}")
    print("  | _ => 0")


if __name__ == "__main__":
    main(sys.argv[1])
