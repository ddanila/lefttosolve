# A square at distance 1124 from an odd power of ten

[The question](https://mathoverflow.net/questions/461569) concerns squares with small digit sum. The [Lean proof](../../proofs/mo-461569.R1.H3.R1.H3.lean) settles the single-power case H3 of the suffix reduction [#180486](https://github.com/lefttosolve2/open-math-agents/pull/180486).

Writing m = 2k + 1 and y = 10^k gives x² − 10y² = 1124. The solution x = 318 for m = 5 explains why testing powers modulo primes coprime to ten leaves a surviving exponent class. Instead, constrain the full pair (x,y).

For y ≥ 202, the map (x,y) ↦ (19x − 60y, 19y − 6x) preserves the equation and strictly decreases y while keeping both coordinates nonnegative. The key inequality 36x² ≤ 361y² reduces to 40464 ≤ y². Testing the 202 possible smaller y by integer square root leaves (42,8) and (318,100).

The inverse map has a single cycle through both seeds modulo 112. Its y coordinates in order are 8, 68, 0, 44, 104, 100, 0, 12. Thus 16 dividing y forces 7 to divide y. This excludes every k ≥ 4, and smaller k cannot give x > 375501.

The argument leaves the two-power equation and the digit-sum branches open.

## Two powers and the surviving residue classes

[Gap.lean](Gap.lean) proves necessary conditions for H4. Suppose x² = 10^a + 10^b + 1024, with x > 375501, a odd, b even and 4 ≤ b ≤ a. Then

* b ≥ 120, a ≥ 183 and 28a > 39b + 56.
* Either a ≡ 3 modulo 60 and b ≡ 0 modulo 120, or a ≡ 5 and b ≡ 2 modulo 120.

The sieve first tests squares at nine primes where 10^60 ≡ 1. Of 900 parity-compatible exponent pairs, five survive. Fermat's theorem at 9901 and 27961 rules out (35,32) and (5,50) respectively. Testing lifts modulo 120 at 73 and 137 leaves three pairs modulo 120.

Since 5 cannot divide both x−32 and x+32, one factor contains all of 5^b. Also 32 divides x for b ≥ 10. Consequently x+32 ≥ 32·5^b. Comparing squares gives 10^a > 100·25^b, and 25^28 > 10^39 gives the stated linear gap.

Both families contain small solutions before imposing the lower bounds, namely 45² = 10³ + 1 + 1024 and 318² = 10⁵ + 10² + 1024. Any finite set of tests modulo numbers coprime to ten admits arbitrarily large lifts of these examples, even with the gap. A full proof needs a further argument that uses the size or factorization of x. The constant term after extracting 10^a varies with b, so the two seeds in the H3 proof no longer suffice.
