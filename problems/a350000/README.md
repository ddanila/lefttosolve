# A350000 square-case mismatch

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
defines arrangement vertices as points lying on any two distinct
segments. It retains all previous segments and adds every chord
between vertices on a face boundary, including chords along that
boundary. For the square these rules change the cell count.

1. Generation one adds the two diagonals. The bounded faces are the
   four triangles with apex at the center.
2. In generation two, each triangle contributes its three sides as
   chords. Its two radial sides are strict subsegments of the original
   diagonals. Adding them leaves the union and the four faces intact,
   but every point of each radial side now belongs to two distinct
   segments. All such points count as arrangement vertices.
3. In generation three, the chords between the radial sides fill each
   triangle. In coordinates where a triangle has vertices `(0,0)`,
   `(1,1)` and `(1,-1)`, every point `(x,y)` with
   `0 < x ≤ 1` and `|y| ≤ x` lies on the chord from `(x,-x)`
   to `(x,x)`. The center is already part of the arrangement.
   The union is now the closed square, so the complement has only
   its unbounded component. With no bounded faces, subsequent
   steps add no chords.

The merged definitions therefore give the square row
`1, 4, 4, 0, 0, …`. The [OEIS square row](https://oeis.org/A350000)
stays at 4 after the first generation. An exact rational-grid check
confirmed the radial interpolation through denominator 32.

This discrepancy does not refute either formal conjunct at size four:
the literal row is eventually the zero polynomial, and the face
restriction holds vacuously after generation three. Recovering the
intended geometry requires distinguishing isolated arrangement
vertices from intervals of collinear overlap, or preventing redundant
boundary chords from producing new vertices.
