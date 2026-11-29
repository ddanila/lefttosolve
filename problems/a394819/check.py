"""Count Faro expression outputs up to relabeling the blocks."""
import argparse
from functools import cache
from math import factorial


def canonical(word):
    labels = {}
    return bytes(labels.setdefault(symbol, len(labels)) for symbol in word)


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
                if symmetric and right_size % left_size == 0:
                    ratio = right_size // left_size
                    shuffled = b"".join(
                        left[i:i + 1] + right[ratio * i:ratio * (i + 1)]
                        for i in range(len(left))
                    )
                    result.add(canonical(shuffled))
                elif left_size % right_size == 0:
                    ratio = left_size // right_size
                    shuffled = b"".join(
                        left[ratio * i:ratio * (i + 1)] + right[i:i + 1]
                        for i in range(len(right))
                    )
                    result.add(canonical(shuffled))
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
