# A254639 finite witnesses

The upstream statement at blob `42f4928a31` counts representations as
`x(x+1)/2 + y(3y+2) + z(3z-2)` with nonnegative indices. Reduction blob
`6ccda3b33c` asks in H1 for a positive argument realizing each count from
1 through 100.

Run `scripts/capped.sh python3 problems/a254639/check_witnesses.py` from the
repository root. The generator enumerates each component through 20,476,
counts the two quadratic components by their sum, and adds the pair counts
over triangular values. The component sequences are strictly increasing
and each component is at least its index, so truncation by value preserves
every triple counted by the upstream definition. The 100 generated
witnesses were also verified using the square test for triangular numbers.
The largest witness is 20,476 and realizes count 100.

A Lean proof would need to prove the truncation and counting identities
before checking a finite certificate. The earlier desk response reported
the leaf solved elsewhere pending review. At 00:31 UTC on December 10 the
public exact-path receipt check returned no pending receipt.

[Bounds.lean](Bounds.lean) proves that the exact upstream count is unchanged
when the three ranges are capped at `min m (sqrt (2*m))`, `min m (sqrt m)`
and `min m (sqrt m)`. It was checked with Lean 4.33.1 against the exact
statement bytes. The same file proves the exact count equals the number
of admissible `(y,z)` pairs. Each pair can contribute only the triangular
index given by the square root of twice its remainder.
