"""Isolate the possible mixed-reflection contribution to the final layer."""
from check_knight_annulus import depth, initial_shell
from check_knight_seed_pairs import pair_layers
from check_knight_sector import sector_layers


def final_births(generation, seeds, shell):
    for births in pair_layers(generation - 1, shell, seeds, generation):
        pass
    return {(x, y) for x, y in births if x > y > 0}


def check_overlap(generation):
    shell, _ = initial_shell(generation - 1)
    shell = {p for p in shell if depth(generation - 1, p) <= 15}
    local = (2 * generation, generation)
    axis = (2 * generation, -generation)
    diagonal = (generation, 2 * generation)
    triple = final_births(generation, (local, axis, diagonal), shell)
    axis_births = final_births(generation, (local, axis), shell)
    diagonal_births = final_births(generation, (local, diagonal), shell)
    stitched = ({p for p in axis_births if p[1] <= generation - 2}
                | {p for p in diagonal_births if p[1] > generation - 2})
    for expected in sector_layers(generation, generation):
        pass
    assert triple == expected
    assert all(depth(2 * generation - 1, p) >= generation for p in triple ^ stitched)
    return len(stitched - triple), len(triple - stitched)


if __name__ == "__main__":
    for generation in (32, 64, 128, 256):
        print(generation, check_overlap(generation), flush=True)
