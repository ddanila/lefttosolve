"""Check the A343017 gap bound with disjoint intervals of subset sums."""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from heapq import merge
from pathlib import Path


def add_term(intervals, term):
    shifted = ((lo + term, hi + term) for lo, hi in intervals)
    merged = []
    for lo, hi in merge(intervals, shifted):
        if merged and lo <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(hi, merged[-1][1]))
        else:
            merged.append((lo, hi))
    return merged


def next_term(intervals, previous, rank):
    cursor = previous + 1
    for lo, hi in intervals:
        if hi < cursor:
            continue
        if cursor < lo:
            gap_length = lo - cursor
            if rank <= gap_length:
                return cursor + rank - 1
            rank -= gap_length
        cursor = hi + 1
    return cursor + rank - 1


def second_gap_below(intervals, bound):
    cursor = bound - 1
    rank = 2
    last = bisect_left(intervals, (bound,)) - 1
    for i in range(last, -1, -1):
        lo, hi = intervals[i]
        if cursor > hi:
            gap_length = cursor - hi
            if rank <= gap_length:
                return cursor - rank + 1
            rank -= gap_length
        cursor = lo - 1
    raise ValueError(f"Fewer than two positive gaps below {bound}")


def check(last_n, published):
    intervals = [(0, 0)]
    previous = 0
    previous_previous = 0
    total = 0
    minimum = (Fraction(1), 0)
    for n in range(1, last_n + 2):
        term = next_term(intervals, previous, n)
        if n in published and term != published[n]:
            raise ValueError(f"Term {n} differs from the published value")
        if n >= 7:
            gap = second_gap_below(intervals, previous_previous)
            minimum = min(minimum, (Fraction(gap, previous_previous), n - 1))
            reflected = total - gap
            middle_index = bisect_left(intervals, (previous + 1,)) - 1
            middle_covered = intervals[middle_index][1] >= total - previous
            if term > reflected or (term == reflected) != middle_covered:
                raise ValueError(f"Reflection bound failed at n={n - 1}")
        intervals = add_term(intervals, term)
        total += term
        previous_previous, previous = previous, term
    return minimum, term


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("last_n", type=int)
    parser.add_argument("--b-file", type=Path)
    args = parser.parse_args()
    if args.last_n < 6:
        parser.error("last_n must be at least 6")
    published = {}
    if args.b_file:
        for line in args.b_file.read_text().splitlines():
            if line and line[0].isdigit():
                n, term = map(int, line.split())
                published[n] = term
    (minimum, index), term = check(args.last_n, published)
    print(f"Minimum gap ratio through n={args.last_n}: {minimum} at n={index}")
    print(f"a({args.last_n + 1}) = {term}")
