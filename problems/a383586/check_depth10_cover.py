"""Combine the depth-ten interval exceptions and scaled published witnesses."""

from math import isqrt
from pathlib import Path
import sys


def has_published_divisor(total):
    return any(total % factor == 0 and
               (17497 <= factor <= 22687 or 17497 <= total // factor <= 22687)
               for factor in range(2, isqrt(total) + 1))


def main(filenames):
    first, second, extra = [set(map(int, Path(name).read_text().split())) for name in filenames]
    common = first & second
    assert len(common) == 69207 and max(common) == 469297
    remaining = {total for total in common if total > 22687 and
                 not has_published_divisor(total)}
    assert len(remaining) == 48842
    remaining.intersection_update(extra)
    assert len(remaining) == 43735 and max(remaining) == 265316
    print("Depth-ten coverage leaves 43,735 totals, all at most 265,316.")


if __name__ == "__main__":
    main(sys.argv[1:])
