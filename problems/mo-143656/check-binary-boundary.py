"""Enumerate binary outside boundary colorings up to cube symmetry and color renaming."""

from collections import Counter
from itertools import combinations, permutations, product


CUBE = list(product(range(2), repeat=3))


def canonical(outside):
    return min(
        tuple(sorted(tuple(vertex[layer] ^ bit for layer, bit in zip(layers, flip))
                     for vertex in outside))
        for layers in permutations(range(3))
        for flip in CUBE
    )


def boundary(outside):
    return [
        (layer, bit)
        for layer in range(3)
        for bit in range(2)
        for _ in range(4 - sum(vertex[layer] == bit for vertex in outside))
    ]


def colorings(ports):
    def generate(colors):
        index = len(colors)
        if index == len(ports):
            yield colors
            return
        forbidden = {color for port, color in zip(ports, colors) if port == ports[index]}
        # A new color is named by its first occurrence.
        for color in range(min(6, max(colors, default=-1) + 2)):
            if color not in forbidden:
                yield from generate(colors + (color,))

    return generate(())


def allowed_colors(outside, ports, colors):
    return [
        set(range(6)) - {color for (layer, bit), color in zip(ports, colors) if vertex[layer] == bit}
        for vertex in outside
    ]


def extends(outside, available):
    neighbors = {
        i: {j for j, other in enumerate(outside)
            if i != j and any(a == b for a, b in zip(vertex, other))}
        for i, vertex in enumerate(outside)
    }

    def search(remaining):
        if not remaining:
            return True
        i = min(remaining, key=lambda vertex: len(remaining[vertex]))
        for color in remaining[i]:
            rest = {
                j: choices - {color} if j in neighbors[i] else choices
                for j, choices in remaining.items()
                if j != i
            }
            if search(rest):
                return True
        return False

    return search(dict(enumerate(available)))


def main():
    for size in (7, 6, 5):
        for outside in sorted({canonical(s) for s in combinations(CUBE, size)}):
            ports = boundary(outside)
            counts = Counter()
            first = {}
            for colors in colorings(ports):
                available = allowed_colors(outside, ports, colors)
                works = extends(outside, available)
                counts[works] += 1
                if not works:
                    key = "all lists nonempty" if all(available) else "empty list"
                    first.setdefault(key, (colors, available))
            labels = ["".join(map(str, triple)) for triple in outside]
            print(size, labels, len(ports), counts, first)


if __name__ == "__main__":
    main()
