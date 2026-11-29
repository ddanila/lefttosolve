"""Derive a uniform distance error bound from the certified ftu growth polytope."""

from collections import deque
from itertools import pairwise, permutations
import sys

from check import net
from polytope import cross, dot, facet_triangles, growth_polytope


SEED = 3


def quotient_distances(graph, seed):
    distance = {seed: 0}
    queue = deque([seed])
    while queue:
        u = queue.popleft()
        for v, *_ in graph[u]:
            if v not in distance:
                distance[v] = distance[u]+1
                queue.append(v)
    assert distance.keys() == graph.keys()
    return distance


def lift_distances(graph, translations):
    """Find shortest paths from the seed to all vertices in the requested cells."""
    remaining = {(u, *delta) for u in graph for delta in translations}
    dist = {}
    frontier = {(SEED, 0, 0, 0)}
    seen = frontier.copy()
    length = 0
    while remaining:
        assert frontier
        reached = frontier & remaining
        dist.update(dict.fromkeys(reached, length))
        remaining -= reached
        if remaining:
            frontier = {
                (v, x+dx, y+dy, z+dz)
                for u, x, y, z in frontier
                for v, dx, dy, dz in graph[u]
            } - seen
            seen.update(frontier)
            length += 1
    return dist


def main(path):
    graph = net(path)
    scale, points, witnesses = growth_polytope(graph)
    quotient = {u: quotient_distances(graph, u) for u in graph}
    cones = []
    for normal, bound in witnesses:
        assert bound == scale
        for face in facet_triangles(points, normal, bound):
            walks = [points[p] for p in face]
            a, b, c = (delta for _, _, delta in walks)
            assert abs(dot(a, cross(b, c))) == 1
            anchors = sorted({anchor for anchor, _, _ in walks} - {SEED})
            detour = min(
                sum(quotient[u][v] for u, v in pairwise((SEED, *order)))
                for order in permutations(anchors)
            )
            # A path through the anchors can shift the lift. Retrace it after
            # inserting the closed walks to cancel the translation.
            separate = sum(quotient[SEED][anchor] for anchor in anchors)
            cones.append((normal, 2*min(detour, separate)))
    lifted = lift_distances(graph, [(0, 0, 0)])
    distances = {u: lifted[u, 0, 0, 0] for u in graph}
    upper_error = max(detour for _, detour in cones) + max(distances.values())
    assert all(h % scale == 0 for p in witnesses.values() for h in p.values())
    lower_error = max(
        (potential[SEED] - potential[u]) // scale
        for potential in witnesses.values() for u in graph
    )
    slack_bound = max(
        detour + distances[u]
        + (witnesses[normal, scale][SEED] - witnesses[normal, scale][u]) // scale
        for normal, detour in cones for u in graph
    )
    print(f"Across {len(cones)} unimodular cones and {len(distances)} residual lifts:")
    print(f"gauge(delta) - {lower_error} <= distance(seed, vertex) <= gauge(delta) + {upper_error}")
    print(f"Shortest-path slack in a maximizing facet: at most {slack_bound}.")


if __name__ == "__main__":
    main(sys.argv[1])
