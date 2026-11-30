"""Screen pairs of partial Faro expressions by whole-block intersections."""

from functools import cache
from itertools import combinations, product

from check import faro


def roots(blocks):
    for left in range(1, blocks):
        yield left, False
        if left % (blocks - left) == 0 or (blocks - left) % left == 0:
            yield left, True


@cache
def masks(blocks, width, depth):
    if blocks == 1 or depth == 0:
        return {(bytes(blocks * width), 1)}
    return set().union(*(root_masks(blocks, width, depth, *root) for root in roots(blocks)))


@cache
def root_masks(blocks, width, depth, split, shuffle):
    result = set()
    for (left, left_groups), (right, right_groups) in product(
        masks(split, width, depth - 1), masks(blocks - split, width, depth - 1)
    ):
        shifted = bytes(label + left_groups for label in right)
        word = faro(left, shifted) if shuffle else left + shifted
        result.add((word, left_groups + right_groups))
    return result


@cache
def bit_masks(mask):
    word, group_count = mask
    groups = [0] * group_count
    for position, label in enumerate(word):
        groups[label] |= 1 << position
    return groups


def compare(width, depth):
    total = 0
    compatible = 0
    surviving = []
    for left, right in combinations(roots(9), 2):
        if not (left[1] or right[1]):
            continue
        left_masks = root_masks(9, width, depth, *left)
        right_masks = root_masks(9, width, depth, *right)
        total += len(left_masks) * len(right_masks)
        count = sum(
            all((a & b).bit_count() % width == 0 for a, b in product(bit_masks(x), bit_masks(y)))
            for x, y in product(left_masks, right_masks)
        )
        compatible += count
        if count:
            surviving.append((left, right))
    return total, compatible, surviving


if __name__ == "__main__":
    for width in (6, 7):
        for depth in (1, 2, 3):
            total, compatible, surviving = compare(width, depth)
            print(width, depth, total, compatible, len(surviving), flush=True)
            if depth == 3:
                print(surviving, flush=True)
