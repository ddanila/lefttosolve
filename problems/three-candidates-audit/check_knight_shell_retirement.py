"""Check when the original shell can be discarded in sampled transfers."""
from check_knight_annulus import depth, initial_shell
from check_knight_sector import representative, sector_layers
from check_vertical_depth_five import MOVES


def verify_retirement(generation, cut):
    k = generation - 1
    initial, _ = initial_shell(k)
    on = {p for p in initial if p == representative(p) and depth(k, p) <= 15}
    for frontier in sector_layers(generation, generation // 2 + 5):
        on.update(frontier)
    assert all(depth(k, p) + 3 < cut for p in frontier)

    def passable(p):
        x, y = p
        return x > y > 0 and p not in on and sum(representative((x + dx, y + dy)) in on
                                   for dx, dy in MOVES) < 2

    lower = cut - 3
    for d in range(lower, cut):
        x = 2 * k - d
        candidates = {(x, y) for y in range(min(x, k + d - lower) + 1)}
        candidates.update((k + j, 2 * k - d - j)
                          for j in range((k - d + 1) // 2, k - lower + 1))
        for x, y in candidates:
            if not lower <= depth(k, (x, y)) < cut or not passable((x, y)):
                continue
            for dx, dy in MOVES:
                target = representative((x + dx, y + dy))
                assert depth(k, target) < cut or not passable(target), (generation, x, y, target)


if __name__ == "__main__":
    for generation in (32, 64, 128, 256, 512):
        verify_retirement(generation, -6 if generation == 32 else -8)
        print(f"Original shell can be discarded after step {generation // 2 + 5} from {generation}")
