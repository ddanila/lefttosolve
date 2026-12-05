"""Enumerate binary outside boundary colorings up to cube symmetry and color renaming."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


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


def replacement_distance(outside, ports, colors):
    """Count the fewest individual boundary replacements needed for a proper outside coloring."""
    costs = [
        Counter(color for (layer, bit), color in zip(ports, colors) if vertex[layer] == bit)
        for vertex in outside
    ]
    earlier_neighbors = [
        [j for j in range(i) if any(a == b for a, b in zip(vertex, outside[j]))]
        for i, vertex in enumerate(outside)
    ]
    best = len(ports) + 1

    def search(assigned, total):
        nonlocal best
        if total >= best:
            return
        i = len(assigned)
        if i == len(outside):
            best = total
            return
        forbidden = {assigned[j] for j in earlier_neighbors[i]}
        choices = sorted(set(range(6)) - forbidden, key=lambda color: (costs[i][color], color))
        for color in choices:
            search(assigned + (color,), total + costs[i][color])

    search((), 0)
    return best


def endpoint_moves(groups):
    """Allow all compatible endpoint pairings, including an unmarked second endpoint."""
    for i, group in enumerate(groups):
        present = [color for color in range(6) if group & (1 << color)]
        absent = [color for color in range(6) if not group & (1 << color)]
        for old, new in product(present, absent):
            toggle = (1 << old) | (1 << new)
            changed = group ^ toggle
            yield groups[:i] + (changed,) + groups[i + 1:]
            for j in range(i + 1, len(groups)):
                other = groups[j]
                if (other & toggle) == (1 << new):
                    yield groups[:i] + (changed,) + groups[i + 1:j] + (other ^ toggle,) + groups[j + 1:]


def extends_with_isolated(outside, groups):
    if groups[6] | groups[7] | groups[8] == 63:
        return False
    available = []
    for a, b, c in outside:
        forbidden = groups[a] | groups[2 + b] | groups[4 + c]
        available.append({color for color in range(6) if not forbidden & (1 << color)})
    return extends(outside, available)


def check_repairs():
    isolated_masks = [sum(1 << color for color in choices) for choices in combinations(range(6), 3)]
    hard_isolated = [
        masks for masks in combinations_with_replacement(isolated_masks, 3)
        if masks[0] | masks[1] | masks[2] == 63
    ]
    hard_count = 0
    for outside in sorted({canonical(s) for s in combinations(CUBE, 5)}):
        ports = boundary(outside)
        counts = Counter()
        for colors in colorings(ports):
            distance = replacement_distance(outside, ports, colors)
            counts[distance] += 1
            if distance < 2:
                continue
            assert distance == 2
            binary_masks = tuple(
                sum(1 << color for port, color in zip(ports, colors) if port == group)
                for group in product(range(3), range(2))
            )
            # One exchange changes at most two groups and cannot remove three conflicts.
            for isolated in hard_isolated:
                one_move = set(endpoint_moves(binary_masks + isolated))
                assert not any(extends_with_isolated(outside, state) for state in one_move)
                assert any(
                    extends_with_isolated(outside, target)
                    for state in one_move
                    for target in endpoint_moves(state)
                )
                hard_count += 1
        print("Single-group replacement distances:", outside, sorted(counts.items()))
    print("Combined hard states requiring exactly two abstract exchanges:", hard_count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repair", action="store_true", help="check the abstract endpoint repair bound")
    if parser.parse_args().repair:
        check_repairs()
        return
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
