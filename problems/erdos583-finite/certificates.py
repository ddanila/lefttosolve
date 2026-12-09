"""Generate path-decomposition witnesses for connected graphs on 2, 4 and 6 vertices."""

from functools import cache
from itertools import combinations, permutations
import json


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
        reached = {0}
        while True:
            expanded = reached | {
                v for i, edge in enumerate(edges) if graph & (1 << i)
                for u, v in (edge, edge[::-1]) if u in reached
            }
            if expanded == reached:
                break
            reached = expanded
        if len(reached) != order:
            continue
        witness = partition(graph, order // 2)
        assert witness is not None, (order, graph)
        used = [
            tuple(sorted(pair)) for path in witness for pair in zip(path, path[1:])
        ]
        assert all(len(set(path)) == len(path) for path in witness)
        assert sorted(used) == [e for i, e in enumerate(edges) if graph & (1 << i)]
        yield graph, witness


if __name__ == "__main__":
    for order in (2, 4, 6):
        for graph, witness in certificates(order):
            print(json.dumps((order, graph, witness), separators=(",", ":")))
