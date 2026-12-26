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
