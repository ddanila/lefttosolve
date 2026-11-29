"""Evolve the annular transfer in one symmetry sector."""
from check_knight_annulus import depth, initial_shell, reflect_sector
from check_vertical_depth_five import MOVES


def representative(position):
    x, y = map(abs, position)
    return max(x, y), min(x, y)


def sector_layers(generation, steps):
    k = generation - 1
    occupied, frontier = initial_shell(k)
    occupied = {p for p in occupied if p[0] >= p[1] >= 0 and depth(k, p) <= 15}
    frontier = {p for p in frontier if p[0] > p[1] > 0}
    for _ in range(steps):
        affected = {representative((x + dx, y + dy))
                    for x, y in frontier for dx, dy in MOVES}
        frontier = {
            (x, y) for x, y in affected
            if x > y > 0 and depth(k, (x, y)) <= 12 and (x, y) not in occupied
            and sum(representative((x + dx, y + dy)) in occupied for dx, dy in MOVES) == 1
        }
        occupied.update(frontier)
        yield frontier


if __name__ == "__main__":
    from check_knight_annulus import annulus_layers

    for generation in (32, 64, 128, 256):
        sector = sector_layers(generation, generation)
        full = annulus_layers(generation, generation)
        for step, (sector_births, full_births) in enumerate(zip(sector, full, strict=True), 1):
            assert reflect_sector(sector_births) == full_births, (generation, step)
        print(f"Sector and full transfers agree from {generation} to {2 * generation}")
