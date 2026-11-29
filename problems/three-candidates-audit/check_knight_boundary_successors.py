"""Certify that births in the known boundary strips have no deep successor."""
from check_depth_twenty import vertical_test
from check_diagonal_depth_eighteen import block as diagonal_block
from check_diagonal_depth_six import layers
from check_vertical_depth_five import MOVES, rows

DEPTH = 20


def strip_rows(k):
    if k < 255:
        diagonal = list(layers({(0, 0)}, k, max_depth=DEPTH))[-1]
        vertical = list(rows({(0, 0)}, k, max_depth=DEPTH))[-1]
    else:
        diagonal = diagonal_block(set(range(0, k - 62, 64)), max_depth=DEPTH)[14]
        outer = {q + offset for q in range(0, 2 * (k - 255) + 1, 512)
                 for offset in (0, 32, 128, 160)}
        vertical = vertical_test(outer)[30]
    return diagonal, vertical


def check_successors(k):
    (diagonal_retained, diagonal_births), (vertical_retained, vertical_births) = strip_rows(k)
    diagonal_on = diagonal_retained | diagonal_births
    vertical_on = vertical_retained | vertical_births

    def occupied(x, y):
        return (2 * k - x, y + k) in vertical_on or (3 * k - x - y, x - k) in diagonal_on

    sources = {(2 * k - d, q - k) for d, q in vertical_births}
    sources.update((k + j, 2 * k - d - j) for d, j in diagonal_births)
    for x, y in sources:
        if not x >= y >= 0:
            continue
        for dx, dy in MOVES:
            u, v = x + dx, y + dy
            depth = min(2 * k - max(abs(u), abs(v)), 3 * k - abs(u) - abs(v))
            if depth > 12 and not occupied(u, v):
                assert sum(occupied(u + a, v + b) for a, b in MOVES) >= 2, (k, x, y, u, v)


if __name__ == "__main__":
    for k in (31, 63, 127, 255, 511, 1023):
        check_successors(k)
    print("No known boundary births have a deep passable successor")
