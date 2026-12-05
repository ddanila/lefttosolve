"""Verify the eleven-core example whose starting coloring needs three exchanges."""

from collections import Counter
from itertools import combinations, product


LAYERS = [
    "45 24 13 46 36 03 25 45 56 23 16",
    "24 36 45 45 26 26 13 01 35 45 36",
    "35 34 14 01 23 35 56 56 24 26 46",
]
OUTSIDE = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (2, 2, 2)]
START = "534210 503241 035142 310245 150423 045123 042513 152340 102534 123045 134052"
STEPS = [
    (0, 1, {4, 5, 12, 15, 30, 33, 36, 40, 54, 57, 60, 63}),
    (0, 2, {38, 40}),
    (1, 3, {1, 5, 30, 35, 48, 52}),
]
OUTSIDE_COLORS = (1, 0, 5, 3, 2, 3)


def adjacent(first, second):
    return any(a == b for a, b in zip(first, second))


def moves(colors, neighbors):
    for first, second in combinations(range(6), 2):
        remaining = {i for i, color in enumerate(colors) if color in (first, second)}
        while remaining:
            pending = [remaining.pop()]
            component = set()
            while pending:
                vertex = pending.pop()
                component.add(vertex)
                new = neighbors[vertex] & remaining
                remaining -= new
                pending.extend(new)
            yield (first, second, component), tuple(
                first + second - color if i in component else color
                for i, color in enumerate(colors)
            )


def main():
    ports = []
    for core in range(11):
        for layer, pairs in enumerate(LAYERS):
            for label in pairs.split()[core]:
                triple = [core] * 3
                triple[layer] = 11 + int(label)
                ports.append(tuple(triple))
    outside = [tuple(11 + label for label in triple) for triple in OUTSIDE]
    vertices = ports + outside
    assert len(set(vertices)) == len(vertices) == 72
    for layer in range(3):
        assert Counter(triple[layer] for triple in vertices) == dict.fromkeys(range(18), 4)

    neighbors = [
        {j for j, other in enumerate(ports) if i != j and adjacent(triple, other)}
        for i, triple in enumerate(ports)
    ]
    boundary = [
        {j for j, port in enumerate(ports) if adjacent(triple, port)} for triple in outside
    ]
    outside_edges = [(i, j) for i, j in combinations(range(len(outside)), 2)
                     if adjacent(outside[i], outside[j])]

    def extends(colors):
        lists = [set(range(6)) - {colors[j] for j in indices} for indices in boundary]
        return any(all(candidate[i] != candidate[j] for i, j in outside_edges)
                   for candidate in product(*lists))

    start = tuple(int(color) for color in START.replace(" ", ""))
    assert all(start[i] != start[j] for i, indices in enumerate(neighbors) for j in indices)
    reached = frontier = {start}
    counts = []
    for distance in range(3):
        counts.append(len(frontier))
        assert not any(extends(colors) for colors in frontier)
        if distance < 2:
            frontier = {new for colors in frontier for _, new in moves(colors, neighbors)} - reached
            reached |= frontier
    assert counts == [1, 83, 4067]

    colors = start
    for step in STEPS:
        colors = next(new for move, new in moves(colors, neighbors) if move == step)
    full = colors + OUTSIDE_COLORS
    assert all(full[i] != full[j] for i, j in combinations(range(len(vertices)), 2)
               if adjacent(vertices[i], vertices[j]))
    print("Nonextendible states at distances 0, 1, 2:", counts)
    print("Verified a full coloring after three exchanges.")


if __name__ == "__main__":
    main()
