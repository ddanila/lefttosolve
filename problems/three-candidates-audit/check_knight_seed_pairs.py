"""Compare the sector transfer with its two independent reflected seed pairs."""
from collections import Counter

from check_knight_annulus import depth, initial_shell
from check_knight_sector import sector_layers
from check_vertical_depth_five import MOVES


def pair_layers(k, shell, seeds, steps):
    frontier = set(seeds)
    occupied = shell | frontier
    neighbors = Counter((x + dx, y + dy) for x, y in occupied for dx, dy in MOVES)
    yield frontier
    for _ in range(1, steps):
        affected = {(x + dx, y + dy) for x, y in frontier for dx, dy in MOVES}
        frontier = {p for p in affected
                    if depth(k, p) <= 12 and p not in occupied and neighbors[p] == 1}
        occupied.update(frontier)
        neighbors.update((x + dx, y + dy) for x, y in frontier for dx, dy in MOVES)
        yield frontier


def pair_horizon(generation):
    geometric = min((4 * generation - 10) // 5, (6 * generation - 9) // 7)
    gated = min((10 * generation - 19) // 12, (6 * generation - 9) // 7)
    return max(3 * generation // 4, geometric, gated)


def paired_sector_layers(generation):
    k = generation - 1
    steps = pair_horizon(generation)
    shell, _ = initial_shell(k)
    shell = {p for p in shell if depth(k, p) <= 15}
    seed = (2 * generation, generation)
    axis_reflection = (2 * generation, -generation)
    diagonal_reflection = (generation, 2 * generation)
    axis = pair_layers(k, shell, (seed, axis_reflection), steps)
    diagonal = pair_layers(k, shell, (seed, diagonal_reflection), steps)
    for h, (axis_births, diagonal_births) in enumerate(zip(axis, diagonal, strict=True)):
        cutoff = 2 * h - generation
        yield ({(x, y) for x, y in axis_births if x > y > 0 and y <= cutoff}
               | {(x, y) for x, y in diagonal_births if x > y > 0 and y > cutoff})


if __name__ == "__main__":
    for generation in (32, 64, 128, 256):
        steps = pair_horizon(generation)
        expected = sector_layers(generation, steps)
        for step, (paired, sector) in enumerate(
            zip(paired_sector_layers(generation), expected, strict=True), 1
        ):
            assert paired == sector, (generation, step)
        print(f"Seed-pair decomposition verified through step {steps} from {generation}", flush=True)
