"""Check the depth-twelve passable-edge cut using only bounded strips."""
from check_diagonal_depth_eighteen import block as diagonal_block
from check_diagonal_depth_six import layers
from check_vertical_depth_eighteen import test_block as vertical_block
from check_vertical_depth_five import MOVES, rows

DEPTH = 18


def occupancy(k):
    if k < 255:
        diagonal = list(layers({(0, 0)}, k, max_depth=DEPTH))[-1]
        vertical = list(rows({(0, 0)}, k, max_depth=DEPTH))[-1]
    else:
        diagonal = diagonal_block(set(range(0, k - 62, 64)), max_depth=DEPTH)[14]
        outer = {q + offset for q in range(0, 2 * (k - 255) + 1, 512)
                 for offset in range(0, 225, 32)}
        vertical = vertical_block(outer, DEPTH)[30]
    return set.union(*diagonal), set.union(*vertical)


def check_cut(k):
    def depth(x, y):
        return min(2 * k - max(abs(x), abs(y)), 3 * k - abs(x) - abs(y))

    def check_source(x, y, on, coordinates):
        if not 10 <= depth(x, y) <= 12:
            return

        def occupied(u, v):
            cell_depth, index = coordinates(u, v)
            assert cell_depth <= DEPTH
            return (cell_depth, index) in on

        def passable(u, v):
            return not occupied(u, v) and sum(occupied(u + dx, v + dy)
                                               for dx, dy in MOVES) < 2

        if passable(x, y):
            for dx, dy in MOVES:
                u, v = x + dx, y + dy
                assert depth(u, v) <= 12 or not passable(u, v), (k, x, y, u, v)

    diagonal, vertical = occupancy(k)
    for d in range(10, 13):
        x = 2 * k - d
        for y in range(min(x, k + d - 10) + 1):
            check_source(x, y, vertical, lambda u, v: (2 * k - u, v + k))
        for j in range((k - d + 1) // 2, k - 9):
            check_source(k + j, 2 * k - d - j, diagonal,
                         lambda u, v: (3 * k - u - v, u - k))


if __name__ == "__main__":
    for k in (31, 63, 127, 255, 511, 1023):
        check_cut(k)
    print("Depth-twelve passable-edge cut verified from bounded strips")
