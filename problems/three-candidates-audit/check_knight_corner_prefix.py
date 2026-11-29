"""Evolve the scale-independent corner region before it can reach sector walls."""
from check_depth_twenty import vertical_test
from check_diagonal_depth_eighteen import block as diagonal_block
from check_knight_sector import sector_layers
from check_vertical_depth_five import MOVES


def corner_depth(x, y):
    return min(-x, -x - y)


def corner_layers(steps):
    # A query is within two coordinate units per step of the new seed.
    # The extra input margin covers both strip reconstructions.
    vertical_outer = {offset - 510 - base
                      for base in range(0, 2 * steps + 1024, 512)
                      for offset in (0, 32, 128, 160)}
    diagonal_outer = {-63 - base for base in range(0, 2 * steps + 256, 64)}
    vertical = set.union(*vertical_test(vertical_outer)[30])
    diagonal = set.union(*diagonal_block(diagonal_outer, max_depth=20)[14])

    occupied = {(-d, q) for d, q in vertical}
    occupied.update((j, -d - j) for d, j in diagonal)
    occupied = {p for p in occupied if corner_depth(*p) <= 15}
    frontier = {(2, 1)}
    occupied.update(frontier)
    yield frontier
    for _ in range(1, steps):
        affected = {(x + dx, y + dy) for x, y in frontier for dx, dy in MOVES}
        frontier = {
            (x, y) for x, y in affected
            if corner_depth(x, y) <= 12 and (x, y) not in occupied
            and sum((x + dx, y + dy) in occupied for dx, dy in MOVES) == 1
        }
        occupied.update(frontier)
        yield frontier


if __name__ == "__main__":
    for generation in (1024, 2048):
        k = generation - 1
        steps = generation // 3 - 2
        reference = sector_layers(generation, steps)
        for step, (corner, sector) in enumerate(zip(corner_layers(steps), reference, strict=True), 1):
            assert corner == {(x - 2 * k, y - k) for x, y in sector}, (generation, step)
        print(f"Common corner model verified for {steps} steps at generation {generation}", flush=True)
