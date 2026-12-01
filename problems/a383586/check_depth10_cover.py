"""Combine the depth-ten interval exceptions and scaled published witnesses."""

from math import isqrt
from pathlib import Path
import argparse


def has_published_divisor(total):
    return any(total % factor == 0 and
               (17497 <= factor <= 22687 or 17497 <= total // factor <= 22687)
               for factor in range(2, isqrt(total) + 1))


def remove_scaled_witnesses(remaining):
    for total in sorted(remaining):
        for factor in range(2, isqrt(total) + 1):
            if total % factor == 0 and any(
                divisor >= 17497 and divisor not in remaining
                for divisor in (factor, total // factor)
            ):
                remaining.remove(total)
                break


def main(filenames, witnesses=None, high_families=()):
    first, second, extra, *near = [set(map(int, Path(name).read_text().split())) for name in filenames]
    common = first & second
    assert len(common) == 69207 and max(common) == 469297
    remaining = {total for total in common if total > 22687 and
                 not has_published_divisor(total)}
    assert len(remaining) == 48842
    remaining.intersection_update(extra)
    assert len(remaining) == 43735 and max(remaining) == 265316
    assert len(near) in (0, 4, 10, 13, 16)
    for exceptions, (size, last) in zip(near[:4], ((16202, 171250), (12631, 126736),
                                                   (12065, 110672), (10485, 108136))):
        remaining.intersection_update(exceptions)
        assert len(remaining) == size and max(remaining) == last

    if len(near) >= 10:
        remove_scaled_witnesses(remaining)
        assert len(remaining) == 10359 and max(remaining) == 107872
        for exceptions, (size, last) in zip(near[4:10], ((9886, 107872), (9724, 107872),
                                                       (9217, 106112), (8418, 103776),
                                                       (7388, 66376), (7365, 66376))):
            remaining.intersection_update(exceptions)
            assert len(remaining) == size and max(remaining) == last
    if len(near) >= 13:
        for exceptions, (size, last) in zip(near[10:13], ((7294, 65528), (6777, 65528),
                                                        (6773, 65528))):
            remaining.intersection_update(exceptions)
            assert len(remaining) == size and max(remaining) == last
        remove_scaled_witnesses(remaining)
        assert len(remaining) == 6771 and max(remaining) == 65528

    if len(near) == 16:
        for exceptions, (size, last) in zip(near[13:], ((6751, 65528), (6721, 65528),
                                                        (6664, 64640))):
            remaining.intersection_update(exceptions)
            assert len(remaining) == size and max(remaining) == last

    if witnesses is not None:
        totals = [int(line.split()[0]) for line in witnesses.read_text().splitlines()]
        assert len(totals) == len(set(totals)) == 6301
        assert set(totals) <= remaining
        remaining.difference_update(totals)
        assert len(remaining) == 363

    if high_families:
        assert min(remaining) >= 22688 and max(remaining) <= 58448

    for filename in high_families:
        remaining.intersection_update(map(int, filename.read_text().split()))
    if high_families:
        assert not remaining

    if remaining:
        print(f"Depth-ten coverage leaves {len(remaining):,} totals from {min(remaining):,} through {max(remaining):,}.")
    else:
        print("Depth-ten coverage leaves no uncovered totals.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exceptions", nargs="+")
    parser.add_argument("--verified-witnesses", type=Path)
    parser.add_argument("--high-families", type=Path, nargs=12)
    args = parser.parse_args()
    if args.verified_witnesses and len(args.exceptions) != 19:
        parser.error("--verified-witnesses requires all 19 interval exception lists")
    if args.high_families and not args.verified_witnesses:
        parser.error("--high-families requires --verified-witnesses")
    main(args.exceptions, args.verified_witnesses, args.high_families or ())
