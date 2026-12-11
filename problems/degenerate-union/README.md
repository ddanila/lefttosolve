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
