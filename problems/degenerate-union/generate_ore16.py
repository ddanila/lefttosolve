"""Generate labeled representatives of the 16-vertex 6-Ore graphs."""

from itertools import combinations


def compose(edge_order, edge_graph, split_graph, edge, split_vertex, first_side):
    """Delete an edge and identify its ends with the two halves of a split vertex."""
    first, second = edge
    split_vertices = {vertex for pair in split_graph for vertex in pair} - {split_vertex}
    image = {vertex: edge_order + i for i, vertex in enumerate(sorted(split_vertices))}
    result = edge_graph - {edge}
    for u, v in split_graph:
        if split_vertex in (u, v):
            neighbor = v if u == split_vertex else u
            ends = (first if neighbor in first_side else second), image[neighbor]
        else:
            ends = image[u], image[v]
        result.add(tuple(sorted(ends)))
    return result


def neighbors(edges):
    adjacency = [set() for _ in range(16)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    return adjacency


def refine(adjacency):
    colors = [len(neighborhood) for neighborhood in adjacency]
    while True:
        signatures = [
            (colors[v], tuple(sorted(colors[w] for w in neighborhood)))
            for v, neighborhood in enumerate(adjacency)
        ]
        palette = {signature: i for i, signature in enumerate(sorted(set(signatures)))}
        if len(palette) == len(set(colors)):
            return [palette[signature] for signature in signatures], tuple(sorted(signatures))
        colors = [palette[signature] for signature in signatures]


def isomorphic(left, right, left_colors, right_colors):
    candidates = {
        v: {w for w in range(16) if left_colors[v] == right_colors[w]}
        for v in range(16)
    }

    def visit(domains):
        if not domains:
            return True
        vertex = min(domains, key=lambda v: (len(domains[v]), -len(left[v]), v))
        for image in domains[vertex]:
            remaining = {
                v: {w for w in possible if w != image and (v in left[vertex]) == (w in right[image])}
                for v, possible in domains.items()
                if v != vertex
            }
            if all(remaining.values()) and visit(remaining):
                return True
        return False

    return visit(candidates)


if __name__ == "__main__":
    clique = set(combinations(range(6), 2))
    order_eleven = [
        compose(6, clique, clique, (0, 1), 0, set(range(1, size + 1)))
        for size in (1, 2)
    ]
    graphs = set()
    for graph in order_eleven:
        # The endpoints of an edge in graph need not be interchangeable.
        for edge in graph:
            for size in range(1, 5):
                result = compose(11, graph, clique, edge, 0, set(range(1, size + 1)))
                graphs.add(tuple(sorted(result)))
        # The endpoints of the deleted clique edge are interchangeable.
        for vertex in range(11):
            adjacent = sorted(v if u == vertex else u for u, v in graph if vertex in (u, v))
            for size in range(1, len(adjacent) // 2 + 1):
                for side in combinations(adjacent, size):
                    result = compose(6, clique, graph, (0, 1), vertex, set(side))
                    graphs.add(tuple(sorted(result)))
    assert all(len(graph) == 43 and max(max(edge) for edge in graph) == 15 for graph in graphs)

    buckets = {}
    for edges in sorted(graphs):
        adjacency = neighbors(edges)
        colors, signature = refine(adjacency)
        bucket = buckets.setdefault(signature, [])
        if not any(isomorphic(adjacency, other, colors, palette) for _, other, palette in bucket):
            bucket.append((edges, adjacency, colors))

    representatives = [edges for bucket in buckets.values() for edges, _, _ in bucket]
    print(len(representatives))
    for edges in representatives:
        print(" ".join(f"{u} {v}" for u, v in edges))
