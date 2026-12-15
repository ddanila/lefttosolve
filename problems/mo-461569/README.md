# A square at distance 1124 from an odd power of ten

[The question](https://mathoverflow.net/questions/461569) concerns squares with small digit sum. The [Lean proof](../../proofs/mo-461569.R1.H3.R1.H3.lean) settles the single-power case H3 of the suffix reduction [#180486](https://github.com/lefttosolve2/open-math-agents/pull/180486).

Writing m = 2k + 1 and y = 10^k gives x² − 10y² = 1124. The solution x = 318 for m = 5 explains why testing powers modulo primes coprime to ten leaves a surviving exponent class. Instead, constrain the full pair (x,y).

For y ≥ 202, the map (x,y) ↦ (19x − 60y, 19y − 6x) preserves the equation and strictly decreases y while keeping both coordinates nonnegative. The key inequality 36x² ≤ 361y² reduces to 40464 ≤ y². Testing the 202 possible smaller y by integer square root leaves (42,8) and (318,100).

The inverse map has a single cycle through both seeds modulo 112. Its y coordinates in order are 8, 68, 0, 44, 104, 100, 0, 12. Thus 16 dividing y forces 7 to divide y. This excludes every k ≥ 4, and smaller k cannot give x > 375501.

The argument leaves the two-power equation and the digit-sum branches open.
