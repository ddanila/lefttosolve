# Removing an edge in the square case

This is work toward `opg-3-edge-coloring-conjecture.R1.H2.R1.H1`. The
target starts with an integer 4-flow on a simple cubic graph containing a
square and asks for an integer 4-flow supported on all but one edge. At
upstream `10541670a5cb479356a5889471413fa55335fef2` the statement blob
was `192a8575ada4323fdbfde4ab972862cf36be9d3f`. Luo, Hao and Zhang
prove the removable-edge theorem for 3-edge-colorable cubic graphs of
girth at most seven. [Removable edges and stability of 4-flow](https://www.sciencedirect.com/science/article/pii/S0012365X26002578)

## Construction

1. At a cubic vertex the three outward flow values sum to zero. Modulo
   four exactly one is two and the other two are equal odd residues.
   Orient each odd edge in its residue-one direction. The two odd edges
   then both enter or both leave each vertex. Their cycles are therefore
   even. Give their edges alternating colors and give all the residue-two
   edges the third color. Represent the three colors by the nonzero
   elements of `(Z/2)^2`.
2. If the square has three colors, one of the colors occurs exactly once.
   Add that color on the square. Exactly its unique edge gets value zero.
   If the square instead alternates colors A and B, consider the cycle
   components on colors A and C, where C is the third color. When the two
   A edges are in different components, swap A and C on one of them.
   The square now has three colors. When they are in the same component,
   a B edge joins two vertices on that cycle. Add B along that edge and
   any simple cycle path connecting its endpoints. The path edges have
   colors A or C, so only the B edge gets value zero.
3. For each binary coordinate, the remaining nonzero edge support has
   degree zero or two at every vertex because the coordinate sum is zero
   and the original graph has degree three. Orient its cycles and give
   each a unit circulation, signed relative to the original edge
   direction. If the two resulting integer circulations are x and y,
   the flow x + 2y has the same support as their union and magnitude at
   most three.

A deterministic check generated three edge-disjoint perfect matchings
on each of 6, 8, 10, 12, 16, 24 and 32 vertices. It checked the
recoloring and the final signed conservation and bounds at every square
in the accepted samples. Of 4,437 squares, 3,159 already had three
colors, 343 required a component swap and 935 used a chord.

[SquareFlow.lean](SquareFlow.lean) checks the finite signed residue
calculation and the lift from a pair of conservative mod-two edge
assignments to the required bounded integer flow. It identifies the
finite degree-two support components, takes a closed trail in each,
and sums their signed unit circulations. It also checks the cubic
incidence count and the outward sum at each vertex.

The initial coloring can use this orientation machinery directly.
Orient the odd support with a unit circulation, then compare each
edge's unit-flow direction with its residue-one direction modulo four.
At a vertex the two residue-one directions both enter or both leave,
whereas the unit circulation has one entering and one leaving. The
comparison therefore gives the two different odd-edge colors. The
initial coloring, square recoloring, and final target theorem still
need to be assembled in Lean.
