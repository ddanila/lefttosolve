"""Generate path-decomposition witnesses for connected graphs on 2, 4 and 6 vertices."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations, permutations
import json


def component_of_zero(edges, graph):
    reached = {0}
    while True:
        expanded = reached | {
            v for i, edge in enumerate(edges) if graph & (1 << i)
            for u, v in (edge, edge[::-1]) if u in reached
        }
        if expanded == reached:
            return reached
        reached = expanded


def certificates(order):
    edges = list(combinations(range(order), 2))
    edge_bit = {edge: 1 << i for i, edge in enumerate(edges)}
    paths = {}
    for length in range(2, order + 1):
        for vertices in permutations(range(order), length):
            if vertices[0] > vertices[-1]:
                continue
            mask = sum(edge_bit[tuple(sorted(pair))] for pair in zip(vertices, vertices[1:]))
            paths[mask] = vertices
    paths_by_edge = [[mask for mask in paths if mask & (1 << i)] for i in range(len(edges))]

    @cache
    def partition(graph, budget):
        if not graph:
            return ()
        if not budget or graph.bit_count() > budget * (order - 1):
            return None
        first = (graph & -graph).bit_length() - 1
        for path in paths_by_edge[first]:
            if path & graph == path:
                rest = partition(graph ^ path, budget - 1)
                if rest is not None:
                    return (paths[path], *rest)
        return None

    for graph in range(1 << len(edges)):
        if len(component_of_zero(edges, graph)) != order:
            continue
        witness = partition(graph, order // 2)
        assert witness is not None, (order, graph)
        used = [
            tuple(sorted(pair)) for path in witness for pair in zip(path, path[1:])
        ]
        assert all(len(set(path)) == len(path) for path in witness)
        assert sorted(used) == [e for i, e in enumerate(edges) if graph & (1 << i)]
        yield graph, witness


def representatives(order):
    edges = list(combinations(range(order), 2))
    edge_bit = {edge: 1 << i for i, edge in enumerate(edges)}
    relabelings = [
        [edge_bit[tuple(sorted((permutation[u], permutation[v])))] for u, v in edges]
        for permutation in permutations(range(order))
    ]
    witnesses = dict(certificates(order))
    covered = set()
    for graph, witness in witnesses.items():
        if graph in covered:
            continue
        indices = [i for i in range(len(edges)) if graph & (1 << i)]
        orbit = {sum(relabeling[i] for i in indices) for relabeling in relabelings}
        assert orbit <= witnesses.keys()
        assert orbit.isdisjoint(covered)
        covered.update(orbit)
        yield graph, witness
    assert covered == witnesses.keys()


PACKED_ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def certificate_digits(order):
    """Use a leading 6 to mark a disconnected cut."""
    witnesses = dict(certificates(order))
    edges = list(combinations(range(order), 2))
    for graph in range(1 << len(edges)):
        witness = witnesses.get(graph)
        if witness is None:
            cut = component_of_zero(edges, graph)
            assert 0 < len(cut) < order
            assert all((u in cut) == (v in cut)
                       for i, (u, v) in enumerate(edges) if graph & (1 << i))
            fields = [6, *sorted(cut)]
        else:
            fields = [vertex for path in witness for vertex in (*path, 6)]
            fields.pop()
        assert len(fields) <= 20
        yield fields


def packed_rows(order):
    for fields in certificate_digits(order):
        fields.extend([7] * (20 - len(fields)))
        yield "".join(
            PACKED_ALPHABET[lo + 8 * hi] for lo, hi in zip(fields[::2], fields[1::2])
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--numeric", action="store_true", help="emit base-eight rows as decimal integers")
    mode.add_argument("--packed", action="store_true", help="emit dense packed tables")
    mode.add_argument("--representatives", action="store_true", help="emit one graph per relabeling class")
    args = parser.parse_args()
    generate = representatives if args.representatives else certificates
    for order in (2, 4, 6):
        if args.numeric:
            for digits in certificate_digits(order):
                print(sum(digit << (3 * i) for i, digit in enumerate([*digits, 1])))
            continue
        if args.packed:
            rows = list(packed_rows(order))
            for offset in range(0, len(rows), 64):
                print("".join(rows[offset : offset + 64]))
            continue
        for graph, witness in generate(order):
            print(json.dumps((order, graph, witness), separators=(",", ":")))
