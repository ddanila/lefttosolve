# A359061 compass digons

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
uses the distinct circles centered at polygon vertices and passing
through other vertices. Its conjecture is that only the two-vertex
case has a bounded face with two edges. [OEIS](https://oeis.org/A359061)

For two vertices, the two equal circles meet transversely at two points.
Each circle gives two arcs between those points. Their two interiors
overlap in a lens, and each interior outside the other gives a crescent.
These are three bounded faces, each bordered by two arcs.

For every `n ≥ 3`, each circle has at least three distinct arrangement
vertices. Fix a circle centered at `c` with radius `r`. Circles of
radius `r` are available at both polygon neighbors of `c` by rotation.
The center separation in each case is the shortest chord and is at most
`r`. Each neighbor circle therefore cuts the fixed circle in two points.
The two pairs lie on different perpendicular bisectors of the respective
center segments and cannot coincide. In particular no circle contributes
a loop edge, and two edges on one circle cannot share both endpoints.

Every arrangement edge lies on a whole circle, which separates the
incident faces on its two sides. Thus a bounded face with two edges
would require arcs from two distinct circles sharing both endpoints.
Those endpoints must be consecutive in the cyclic list of arrangement
vertices on each circle, in one of the two arc directions. Ruling out
such pairs would suffice for the exclusion.

A floating-point screen through `n = 20` computed pairwise intersections,
deduplicated coordinates at nine decimal places, and compared the
unordered endpoint pairs of consecutive vertices on each circle. The
two-vertex case gave one pair occurring four times. No pair repeated at
any size from 3 to 20. This screen uses numerical tolerances for merging
points and recognizing tangencies. A uniform separation argument for
the candidate arc pairs is still missing.
