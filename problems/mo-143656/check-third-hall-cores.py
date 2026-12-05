"""Enumerate minimal deficient core graphs and their residual layer assignments."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def minimal_hall_graphs(size):
    for rows in combinations_with_replacement(range(1, 1 << (size - 1)), size):
        exposure = 4 * size - sum(row.bit_count() for row in rows)
        if exposure not in (4, 5, 6) or 2 * size > exposure + 5:
            continue
        # Each good color requires a distinct blocking slot at each target.
        spare_slots = exposure - 4
        if sum(2 - spare_slots // row.bit_count() for row in rows) > 5:
            continue
        if any(sum(row >> label & 1 for row in rows) > 4 for label in range(size - 1)):
            continue
        for subset in range(1, (1 << size) - 1):
            neighbors = 0
            for index, row in enumerate(rows):
                if subset >> index & 1:
                    neighbors |= row
            if neighbors.bit_count() < subset.bit_count():
                break
        else:
            yield exposure, rows


def layer_patterns(rows, layers):
    choices = []
    for row in rows:
        degrees = Counter(layer for label, layer in enumerate(layers) if row >> label & 1)
        if any(degree > 2 for degree in degrees.values()):
            return
        open_layers = [layer for layer in range(3) if degrees[layer] < 2]
        choices.append(list(combinations(open_layers, 4 - row.bit_count())))
    for forbidden_ports in product(*choices):
        degrees = Counter(layer for ports in forbidden_ports for layer in ports)
        if any(degree > 2 for degree in degrees.values()):
            continue
        # The sorted rows choose a core ordering only up to ties.
        if any(
            rows[index - 1] == row and forbidden_ports[index - 1] > forbidden_ports[index]
            for index, row in enumerate(rows)
            if index
        ):
            continue
        yield forbidden_ports


def main():
    for size in range(2, 5):
        graphs = Counter()
        layered = Counter()
        for exposure, rows in minimal_hall_graphs(size):
            graphs[exposure] += 1
            for layers in product(range(3), repeat=size - 1):
                layered[exposure] += sum(1 for _ in layer_patterns(rows, layers))
        print(size, dict(sorted(graphs.items())), dict(sorted(layered.items())))


if __name__ == "__main__":
    main()
