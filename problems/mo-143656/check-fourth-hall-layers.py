"""Enumerate layered fourth-color terminal forms modulo relabeling."""

from collections import Counter
from itertools import combinations, permutations, product


def bits(indices):
    return sum(1 << j for j in indices)


def relabelings(size):
    for p in permutations(range(size)):
        yield (
            p,
            [
                bits(p[i] for i in range(size) if mask >> i & 1)
                for mask in range(1 << size)
            ],
        )


def canonical(layers, rows, forbidden, original):
    sig = []
    for p, pm in relabelings(len(layers)):
        for q, qm in relabelings(3):
            new_layers = tuple(q[layers[p.index(i)]] for i in range(len(p)))
            sig.append(
                (
                    new_layers,
                    tuple(
                        sorted(
                            (pm[a], qm[b], qm[c])
                            for a, b, c in zip(rows, forbidden, original)
                        )
                    ),
                )
            )
    return min(sig)


def admits_terminal_colors(forbidden, original, capacities, shared):
    """Test reservations at F only, allowing additional reservations outside S."""
    residual_count = [sum(f >> d & 1 for f in forbidden) for d in range(3)]
    choices = [
        list(
            combinations(
                [c for c in range(3) if shared != (d, c)],
                capacities[d] - residual_count[d],
            )
        )
        for d in range(3)
    ]
    for owners in product(*choices):
        available = [
            set(range(3))
            - set(cs)
            - ({shared[1]} if shared and shared[0] == d else set())
            for d, cs in enumerate(owners)
        ]
        candidates = []
        for residual, ports in zip(forbidden, original):
            required = set().union(
                *(available[d] for d in range(3) if residual >> d & 1)
            )
            ds = [d for d in range(3) if (ports & ~residual) >> d & 1]
            candidates.append(
                [
                    (ds, cs)
                    for cs in product(*(owners[d] for d in ds))
                    if len(set(cs)) == len(cs) and required <= set(cs)
                ]
            )
        for assigned in product(*candidates):
            incidences = [(d, c) for ds, cs in assigned for d, c in zip(ds, cs)]
            if len(set(incidences)) == len(incidences):
                return True
    return False


# Row masks name eligible labels. Fixed masks name the residual
# forbidden layers when their positions are forced up to relabeling.
CASES = [
    ("3 / 211", (3, 3, 1), (1, 1, 6)),
    ("3 / 210", (3, 3, 3), (1, 1, 2)),
    ("3 / 111", (3, 3, 3), (1, 2, 4)),
    ("4 / 111-a", (3, 5, 6, 7), None),
    ("4 / 111-b", (1, 6, 7, 7), None),
]


def main():
    for name, rows, forced in CASES:
        results = set()
        for layers in product(range(3), repeat=len(rows) - 1):
            layer_counts = [
                Counter(layers[j] for j in range(len(layers)) if row >> j & 1)
                for row in rows
            ]
            if any(max(c.values()) > 2 for c in layer_counts):
                continue
            residual_choices = [
                list(
                    combinations([d for d in range(3) if c[d] < 2], 3 - row.bit_count())
                )
                for row, c in zip(rows, layer_counts)
            ]
            forbidden_cases = (
                [forced]
                if forced
                else (
                    tuple(bits(r) for r in residual)
                    for residual in product(*residual_choices)
                )
            )
            for forbidden in forbidden_cases:
                if any(
                    row.bit_count() + mask.bit_count() != 3
                    for row, mask in zip(rows, forbidden)
                ):
                    continue
                if any(
                    any(c[d] == 2 and mask >> d & 1 for d in range(3))
                    for c, mask in zip(layer_counts, forbidden)
                ):
                    continue
                if not forced and any(
                    sum(mask >> d & 1 for mask in forbidden) != 1 for d in range(3)
                ):
                    continue
                original_cases = [
                    [
                        mask
                        for mask in range(8)
                        if mask.bit_count() >= 2
                        and mask & f == f
                        and all(not (mask >> d & 1) or c[d] < 2 for d in range(3))
                    ]
                    for c, f in zip(layer_counts, forbidden)
                ]
                for original in product(*original_cases):
                    if name.startswith("3 / 21") and original[:2] != (7, 7):
                        continue
                    if name == "3 / 211" and original[-1] != 7:
                        continue
                    for shared in [None, *product(range(3), repeat=2)]:
                        capacity = tuple(
                            3 - (shared is not None and shared[0] == d)
                            for d in range(3)
                        )
                        if any(
                            sum(mask >> d & 1 for mask in original) > capacity[d]
                            for d in range(3)
                        ):
                            continue
                        if admits_terminal_colors(
                            forbidden, original, capacity, shared
                        ):
                            results.add(
                                (
                                    sum(capacity),
                                    canonical(layers, rows, forbidden, original),
                                )
                            )
        print(
            name,
            len(results),
            dict(sorted(Counter(capacity for capacity, _ in results).items())),
        )


if __name__ == "__main__":
    main()
