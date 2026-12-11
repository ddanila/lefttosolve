# Small counterexamples to the five-color union conjecture

A counterexample contains a 6-critical subgraph: choose a minimal
subgraph that is not 5-colorable. The two constituent graphs restrict
to a forest and a 2-degenerate graph on that subgraph. Assign each
edge in their intersection to just one part. On $n$ vertices their
edge counts are at most $n-1$ and $2n-3$, respectively, so $m\le3n-4$.

For a 6-critical graph that is not 6-Ore, Theorem 6 of Kostochka and
Yancey gives $10m\ge28n-8$. Combined with $m\le3n-4$, this gives
$n\ge16$. A 6-Ore graph has order $1$ modulo 5. The only possible
orders below 16 are 6 and 11. The graph at order 6 is $K_6$ and has
15 edges, exceeding the bound $3n-4=14$.

At order 11 the 6-Ore graph is the Ore composition of two copies
of $K_6$. Write the nonadjacent separator vertices as $x,y$. The
edge side induces $K_6-xy$, with four vertices outside the separator.
On the split side each of the five interior vertices is adjacent to
exactly one of $x,y$, and there are no edges between the two interiors.

The graph has 29 edges, so a partition must attain both bounds:
10 forest edges and 19 edges in the 2-degenerate part. In a reverse
degeneracy order for the latter, the first two vertices are adjacent
and every later vertex has exactly two earlier neighbors. The split
side's first interior vertex must belong to that initial pair. Without
any earlier split-side interior vertex it has at most one possible
earlier neighbor. The initial pair therefore contains no edge-side
interior vertex, because there are no edges between interiors.

Every edge-side interior vertex now contributes exactly two edges to
earlier vertices in the edge side, counting $x,y$ as part of that side.
There is no separator edge, so the 2-degenerate part uses at most eight
of the edge side's fourteen edges. The forest would need at least six
edges on six vertices, which is impossible.

Thus any counterexample contains a 6-critical subgraph on at least 16
vertices. An independent exhaustive check of the two order-11 split
types also found no valid partition. The bound leaves orders 16 and
above open.

[Kostochka and Yancey, *A Brooks-type result for sparse critical graphs*](https://arxiv.org/abs/1408.0846)

## The order-16 case

For a non-Ore critical graph at order 16, the lower and upper bounds
both give 44 edges. Every edge partition then has 15 forest edges and
29 edges in the 2-degenerate part. The forest is a spanning tree.

A 6-Ore graph at order 16 has 43 edges and is a composition of pieces
of orders six and eleven. Suppose its 2-degenerate part has 29 edges,
so its reverse degeneracy order again starts with an edge and every
later vertex has two earlier neighbors. Apply the separator argument
above to the outer composition. Its initial pair includes a vertex
interior to the split side. The first edge-side interior vertex needs
both outer separator vertices as its two earlier neighbors. Therefore
the restricted order on the edge side begins with those two
nonadjacent vertices and every other vertex has two earlier neighbors.

If the edge-side piece originally had order six, the forest would
have six edges inside that piece, as in the order-11 proof. Otherwise,
the edge-side graph is an order-11 Ore graph with one edge deleted.
Let $u,v$ be the separator of its inner composition. The endpoints of
the deleted edge were adjacent before deletion, so they cannot lie
in opposite interiors of the inner separator. Neither can both be
$u,v$, which were already nonadjacent. If neither endpoint belongs
to the inner split-side interior, its first vertex cannot get two
earlier neighbors, since it sees at most one of $u,v$. Thus one of
the two initial vertices belongs to that interior, and neither
belongs to the inner edge-side interior. Every one of the four
inner edge-side interior vertices then contributes two edges in
the 2-degenerate part. The deleted edge lies outside the inner
edge side, which still has fourteen edges. Its six forest edges
again yield a contradiction.

Consequently, a 6-Ore counterexample of order 16 must have 15 forest
edges and 28 edges in the 2-degenerate part. The latter is exactly
one edge below its degeneracy bound. This reduces the Ore case to a finite partition search.

### Exact Ore search

The generator forms the two order-11 Ore graphs, composes each with
$K_6$ in both orientations, and removes duplicates by checking graph
isomorphism. It prints 48 distinct representatives. The partition
search removes vertices in a degeneracy order, assigning edges to
later vertices either to the forest or to the 2-degenerate part. The
maximum budget for the latter is two edges per removed vertex, then
one edge when two vertices remain. The order-16 constraint allows
exactly one edge of slack. The search rejects a branch when a forest
edge closes a cycle or when an entire forest component has lost all
remaining vertices and can no longer join the spanning tree.

From the repository root, run:

```sh
python3 problems/degenerate-union/generate_ore16.py > .oma/6-ore16.txt
c++ -O3 -std=c++20 problems/degenerate-union/check_ore_partitions.cpp -o .oma/check-6-ore16
scripts/capped.sh .oma/check-6-ore16 < .oma/6-ore16.txt
```

The full run excluded all 48 representatives after examining 61,230,976
search states. A separate positive test recovered a spanning tree and a
2-degenerate complement, and both were verified independently. The
remaining order-16 case is a non-Ore critical graph with 44 edges.
