# A275300

[Sun’s conjecture](https://oeis.org/A275300) counts ordered triples with a nonnegative cube coordinate w. Following @wzwzwz9394’s desk note #2427663, the [reduction](../../reductions/oeis-a275300.R2.lean) uses two distinct pairs (w,s) satisfying

    3n = 2(u² + uv + v²) + s⁴ + 3w³

for some integers u,v. The [lifting proof](../../proofs/oeis-a275300.R2.H1.lean) chooses the common sign of u,v so that 3 divides s² − u + v. With y the quotient, the coordinates y+u, y, y−v have sum s² and squared norm n−w³. Reordering places the smallest absolute value in the middle and a nonnegative coordinate first. The tuple recovers w and the nonnegative square root s, so different pairs give distinct tuples.

The reduction provides a witness at each of the eleven listed values and two at 4, 63 and 124. H2 remains open. It asks for two distinct pairs everywhere else. Local enumeration through 20,000 found no further exceptions. This stronger sufficient condition could fail even if the original conjecture holds.
