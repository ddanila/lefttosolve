"""Count Faro expression outputs up to relabeling the blocks."""
import argparse
from functools import cache
from math import factorial


BYTE_IDENTITY = bytes(range(256))


def canonical(word, label_count=None):
    if label_count is None:
        labels = dict.fromkeys(word)
    else:
        # Join operands have disjoint labels covering this entire range.
        labels = sorted(range(label_count), key=word.find)
    translation = bytearray(BYTE_IDENTITY)
    for index, symbol in enumerate(labels):
        translation[symbol] = index
    return word.translate(translation)


def faro(left, right):
    """Interleave one card from the shorter side with a group from the longer side."""
    left_shorter = len(left) <= len(right)
    short, long = (left, right) if left_shorter else (right, left)
    ratio = len(long) // len(short)
    width = ratio + 1
    result = bytearray(len(left) + len(right))
    result[0 if left_shorter else ratio::width] = short
    start = int(left_shorter)
    for offset in range(ratio):
        result[start + offset::width] = long[offset::ratio]
    return bytes(result)


@cache
def patterns(blocks, size, symmetric=True):
    if blocks == 1:
        return {bytes(size)}
    result = set()
    for left_size in range(1, blocks):
        right_size = blocks - left_size
        translate = bytes((symbol + left_size) % 256 for symbol in range(256))
        for left in patterns(left_size, size, symmetric):
            for right_word in patterns(right_size, size, symmetric):
                right = right_word.translate(translate)
                result.add(left + right)
                if (symmetric and right_size % left_size == 0) or left_size % right_size == 0:
                    result.add(canonical(faro(left, right), blocks))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", type=int, choices=range(1, 256))
    parser.add_argument("sizes", type=int, nargs="+")
    parser.add_argument("--right-divides-left", action="store_true")
    args = parser.parse_args()
    for size in args.sizes:
        if size < 1:
            parser.error("block sizes must be positive")
        count = len(patterns(args.blocks, size, not args.right_divides_left))
        print(args.blocks, size, count, count * factorial(args.blocks))
