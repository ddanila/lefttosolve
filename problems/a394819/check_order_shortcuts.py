"""Count adjacent representative pairs eligible for structural ordering checks."""

from collections import Counter

from check import patterns
from generate_ordinal_certificate import ordinal_certificate


def addresses(blocks, width):
    for left_size in range(1, blocks):
        right_size = blocks - left_size
        shuffles = left_size % right_size == 0 or right_size % left_size == 0
        for left in range(len(patterns(left_size, width))):
            for right in range(len(patterns(right_size, width))):
                yield left_size, left, right, False
                if shuffles:
                    yield left_size, left, right, True


def count_shortcuts(blocks, width):
    count, representatives, _ = ordinal_certificate(blocks, width)
    joins = list(addresses(blocks, width))
    assert len(joins) == count
    shortcuts = Counter()
    for first, second in zip(representatives, representatives[1:]):
        split, left, right, shuffle = joins[first]
        next_split, next_left, next_right, next_shuffle = joins[second]
        if split != next_split or shuffle != next_shuffle:
            shortcuts["evaluate"] += 1
        elif not shuffle and (left, right) < (next_left, next_right):
            shortcuts["concatenation"] += 1
        elif shuffle and ((left == next_left and right < next_right)
                          or (right == next_right and left < next_left)):
            shortcuts["shuffle with fixed child"] += 1
        else:
            shortcuts["evaluate"] += 1
    assert sum(shortcuts.values()) == len(representatives) - 1
    return shortcuts


if __name__ == "__main__":
    for blocks in range(2, 10):
        print(blocks, dict(count_shortcuts(blocks, 6)))
