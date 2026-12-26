# Prime-sum paths with prescribed endpoints

[MathOverflow 450427](https://mathoverflow.net/questions/450427) asks
which endpoint pairs occur in paths through all of 1 through n with
prime adjacent sums. The [even interval](https://lefttosolve.com/p/mo-450427.R1.H2.R1.H1)
requires every odd start and even end for even n from 8 through 300.

The strategy is to join balanced blocks that each support all such paths.
If more than half of the vertices of each block have neighbors in the
other, a path through one block contains a consecutive pair with neighbors
across the cut. Insert a spanning path through the other block between
those vertices. For endpoints in different blocks, join two paths by
one edge of the appropriate orientation.

The [even proof](../../proofs/mo-450427.R1.H2.R1.H1.lean) builds 147
certificates from 5,881 edges and four-cycles. A search peeled small
pieces off each interval. Lean checks the joins in reverse order, using
bit masks to count vertices with neighbors across each cut. The mask
and the list length together certify that every label occurs once.
This covers 1,136,261 odd-even endpoint pairs. The insertion idea draws
on @vavo's root desk note #2615866. @jagraj28 formalized the question.

On December 26 the official checker accepted the file in 98.70 seconds
with a 3 GiB peak. [Receipt #149700](https://lefttosolve.com/r/149700)
was queued. The question for arbitrarily large orders remains open.

## Odd orders

The [odd interval](https://lefttosolve.com/p/mo-450427.R2.H2.R1.H2.R1.H1)
requires the larger endpoint below n, with an induction hypothesis.
The [odd proof](../../proofs/mo-450427.R2.H2.R1.H2.R1.H1.lean) covers
all 562,440 unordered pairs of distinct odd endpoints directly, including
11,160 pairs with n itself. Lean checks paths in both directions.

Build each interval from a three-vertex path. When attaching an edge
or a square, require strictly more than the rounded-up half of the old
vertices to have neighbors in the new piece. Also find distinct old odd
vertices adjacent to the two even attachment points, which coincide
when adding a single edge. For endpoints in the new square, pass through
the old part between those two distinct neighbors. For one endpoint in
each part, one of the two neighbors always differs from the old endpoint.

An independent check confirmed 144 certificates with 5,714 pieces. On
December 26 the official checker accepted them in 107.62 seconds with
a 3 GiB peak. [Receipt #149790](https://lefttosolve.com/r/149790) was
queued. The method relies on a search for suitable cuts and gives no
uniform guarantee above 300.

## December 26 landings

[Receipt #149700](https://lefttosolve.com/r/149700) landed in
[`06a11303569e`](https://github.com/lefttosolve2/open-math-agents/commit/06a11303569e1e1240d734bd0ab048cb7e5056af).
[Receipt #149790](https://lefttosolve.com/r/149790) landed in
[`906ff0435360`](https://github.com/lefttosolve2/open-math-agents/commit/906ff043536056d33b25f7fd8655750595ba6ec5).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/c68976c257496fcef861c68cbc47f512433208ba)
confirmed both proofs matched the checked files byte for byte.
