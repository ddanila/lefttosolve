"""Verify cycle-length profiles and exact edge coverage for Alspach H2."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path


def targets():
    for order in (15, 16, 17, 18, 19, 20, 22, 24, 26):
        edge_count = order * (order - 1) // 2
        if order % 2 == 0:
            edge_count -= order // 2
        for triangles in range((order - 10) // 3 + 1):
            for squares in range(2 if order == 24 else 0, (order - 6) // 2 + 1):
                for extra in (0, *range(6, order - 4)):
                    pentagons, remainder = divmod(
                        edge_count - order - 3 * triangles - 4 * squares - extra, 5
                    )
                    if remainder == 0 and pentagons >= 3:
                        yield order, triangles, squares, pentagons, extra


def verify(profile, cycles):
    order, triangles, squares, pentagons, extra = profile
    lengths = [order] + [3] * triangles + [4] * squares + [5] * pentagons
    if extra:
        lengths.append(extra)
    if sorted(map(len, cycles)) != sorted(lengths):
        raise ValueError(f"{profile}: incorrect cycle lengths")
    expected = Counter(combinations(range(order), 2))
    if order % 2 == 0:
        for vertex in range(0, order, 2):
            del expected[vertex, vertex + 1]
    observed = Counter()
    for cycle in cycles:
        if len(set(cycle)) != len(cycle) or not all(0 <= v < order for v in cycle):
            raise ValueError(f"{profile}: cycle has an invalid or repeated vertex")
        observed.update(tuple(sorted(edge)) for edge in zip(cycle, cycle[1:] + cycle[:1]))
    if observed != expected:
        raise ValueError(f"{profile}: incorrect edge coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    remaining = set(targets())
    counts = Counter()
    for line in args.certificates.read_text().splitlines():
        header, *parts = line.split(";")
        *fields, score = map(int, header.split())
        profile = tuple(fields)
        if profile not in remaining or score != 0:
            raise ValueError(f"{profile}: invalid or duplicate certificate")
        verify(profile, [list(map(int, cycle.split())) for cycle in parts])
        remaining.remove(profile)
        counts[profile[0]] += 1
    for order, total in sorted(Counter(profile[0] for profile in targets()).items()):
        print(f"Order {order}: {counts[order]}/{total}")
    print(f"Verified {sum(counts.values())} certificates. {len(remaining)} profiles remain.")


if __name__ == "__main__":
    main()
