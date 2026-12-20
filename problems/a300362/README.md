# A300362 by square divisors

[Sun's conjecture](https://oeis.org/A300362/internal) asks for at least one
representation at every index, with at least two outside the specified
exceptions. The [Lean reduction](../../reductions/oeis-a300362.R1.lean)
proves that **a(n) ≤ a(d²n) for every positive integer d**. Scaling the
four coordinates by d² multiplies both square roots by d, preserves even w
and gives an injection. The representation sets are finite because each
coordinate is at most n.

Write E = {7, 9, 14, 19, 22, 26, 34, 41} and B = {1, 2, 3, 5, 10, 11, 13, 15}.
The [finite proof](../../proofs/oeis-a300362.R1.H1.lean) supplies a tuple at
0 and each member of E and B, plus two distinct tuples at each 4e for e in E.
Thus every index on a listed ray has a representation. Every positive
square multiple of 4e has at least two.

## Exact remaining obligation

Outside {0} ∪ E ∪ B, show that a(n) ≥ 2 whenever n is squarefree or
n = p²m with p an odd prime and m in E ∪ B. These indices are never divisible
by four, so the original conjecture also implies this obligation.

For the converse, use strong induction. Whenever 4 divides n, remove it
first. Otherwise remove any prime square that divides n. A singleton at n
forces a singleton at the quotient by monotonicity and induction. Removing
4 from a positive index leaves either an isolated exception, contradicted
by the two explicit tuples, or a listed ray, which stays listed. Removing
an odd prime square leaves a quotient indivisible by 4, so only E and B
remain possible. This is precisely the prime-square case above.

The Dec 12 desk note by @wzwzwz9394 studies exact scaling by four. The
closed [PR #136935](https://github.com/lefttosolve2/open-math-agents/pull/136935)
split by parity. The square-divisor argument handles all odd primes as well.

## Verification

The stock checker accepted both files using the statement at upstream
12d6c2a44d. [Receipt #92585](https://lefttosolve.com/api/submissions/4d03ec35ff11dedd2d08f405)
covers the merged reduction. H1 has competing submissions.
[Receipt #97853](https://lefttosolve.com/api/submissions/e51294439db575811dcd8deb)
and [PR #295198](https://github.com/lefttosolve2/open-math-agents/pull/295198)
cover the follow-up reduction.

## Reducing the sixteen families further

The [follow-up reduction](../../reductions/oeis-a300362.R1.H2.R1.lean)
removes 9 as an independent base. For primes p ≥ 5 the pair at p² scales
to 9p². For p = 3 the tuples (81,0,0,0) and (61,30,44,2) work at 81.
The remaining H2 still requires the p² case itself.

The [rotation proof](../../proofs/oeis-a300362.R1.H2.R1.H1.lean) gives two
representations at 7p² whenever p = a²+b² for unequal positive a,b. This
includes every prime p congruent to 1 modulo 4. At p = 5 the construction
gives (1,112,68,116) and (65,80,100,100) at index 175.

Write N = p². Keep x+2y = 9N and z+2w = 12N. In the complementary
coordinates u = 2x−y and v = 2z−w, the norm equation becomes
u²+v² = 20N². Start with p(a²−b²,2ab), swap the entries and choose signs
to get (C,S) with C congruent to N and S congruent to 0 modulo 5.
The proof checks this orientation modulo 5, including p = 5.
Then (u,v) = (−2C−4S,4C−2S) works for either sign of S. The radius
√20 N is less than 9N/2, so the inverse coordinates are nonnegative.
The congruences ensure integrality, w is even, and S ≠ 0 separates the
two x values.

The stock checker accepted both staged files. R1 and the follow-up
reduction [#295198](https://github.com/lefttosolve2/open-math-agents/pull/295198)
merged. A competing [PR #307630](https://github.com/lefttosolve2/open-math-agents/pull/307630)
covers the rotation proof. The remaining hypothesis still requires the
squarefree cases and fifteen prime-square families, with only primes
congruent to 3 modulo 4 at base 7.

## Descent at primes congruent to 3 modulo 4

[Rigidity.lean](Rigidity.lean) proves an exact count for **every** base n.
Write x + 2y = r² and z + 2w = 3s². For p prime congruent to 3 modulo 4,
the tuples at p²n with p dividing both r and s are precisely the tuples at
n scaled by p². Consequently

    a(p²n) = a(n) + #{tuples at p²n with p ∤ r or p ∤ s}.

To see why, first suppose the index and both linear forms are divisible
by p. Modulo p the norm equation gives 5(y² + w²) = 0. Since p differs
from 5 and −1 is a nonsquare, y and w vanish, then x and z vanish too.
Divide all coordinates by p. When both roots were multiples of p, the
index and linear forms are still divisible by p, so repeat. The final
roots are r/p and s/p, and the final w is even since p is odd. This
argument includes p = 3 without cancelling 3 in the residue field.

In particular, at 7p² the rotation above fixes r = 3p and s = 2p.
For these primes it can only reproduce a scaled tuple. At any base with
a single representation a second tuple requires changing at least one
root modulo p. Constructing such tuples uniformly remains open.

Lean 4.33.1 checked the file against statement c508ae6750 and merged
reduction 8423e5aacf. The axiom audit for `A300362Descent.count` lists
only `propext`, `Classical.choice` and `Quot.sound`.

## Two constructions with varying roots

[Binary.lean](Binary.lean) proves that a(7p²) ≥ 2 under either of the
following hypotheses on natural numbers u and b. Both require b > 0
and 5 dividing ub. Neither requires p to be prime.

| p | Range | Root r of x + 2y | Root s of (z + 2w)/3 |
| --- | --- | --- | --- |
| u² + 2b² | u ≥ 4b | 3u² + 6ub − 6b² | 2u² − 2ub − 4b² |
| u² + 6b² | u ≥ 8b | 3u² + 8ub − 18b² | 2u² − 4ub − 12b² |

For example, (u,b) = (15,1) and (25,1) give 227 and 631 respectively.
These primes are 3 and 7 modulo 8. Increasing u by multiples of 10
gives infinitely many indices in each family, with no assertion that
the resulting p are all prime.

The search used the identity

    (2x−y)² + (2z−w)² = 245p⁴ − r⁴ − 9s⁴.

Choosing quadratic r and s makes the right side a homogeneous octic.
Factoring over the Gaussian rationals gave conjugate quartics. Solving
the two linear systems for the coordinates introduces denominators of
5. The proof checks the resulting formulas directly, without depending
on a factorization oracle. Substituting u = 4b+t or u = 8b+t makes
all coefficients in the numerators of x, y, z and w/2 nonnegative.
A calculation modulo 5 verifies integrality. In the first family x > p²,
and in the second x < p². Thus both differ from the scaled seed
(p²,4p²,4p²,4p²).

Lean 4.33.1 verified both theorems against the merged reduction.
Both axiom checks returned only `propext`, `Classical.choice` and
`Quot.sound`. The hypotheses leave primes uncovered, including 11.

## Removing the congruence restriction for two sectors

[The sector proof](../../proofs/oeis-a300362.R1.H2.R1.H2.R1.H1.lean) proves that a(7p²) > 1 whenever
p = u² + 2b² with u,b positive and either 5u ≤ 6b or 5b ≤ 3u.
This removes the condition 5 ∣ ub in that range. Lean examples include
p = 3, 11, 19 and 43. At p = 11 the second tuple is (365,502,428,386).
Its roots are 37 and 20, whereas scaling gives 33 and 22.

For 3u ≥ 5b the construction selects one of six polynomial tuples.
The table specifies which congruences to use, in order, and where to
switch from the near formula to the far one.

| Case | Condition modulo 5 | Switch to far at |
| --- | --- | --- |
| A | u = b or u = 3b | u ≥ 6b |
| B | u = 2b or u = 4b | u ≥ 4b |
| C | ub = 0 | u ≥ 4b |

Each formula gives 5x, 5y, 5z and 5w/2. Their residues vanish by a
calculation in ℤ/5ℤ. For an upper cutoff cb in the table, write
h = 3u − 5b and l = cb − u. In the near range both are nonnegative
and l is positive. Multiplying the quartics by (3c − 5)⁴ expresses
them as polynomials with nonnegative coefficients in h and l.
The same test on a coordinate difference separates the new tuple from
the scaled seed. Case B uses y because its x difference changes sign.
In the far range the parameters are u − cb and b.

For 5u ≤ 6b use the pair (2b,u), whose norm is 2p. Its first parameter
is even. Every numerator, including that for w/2, is divisible by four,
and both roots are even. Dividing by four preserves the parity condition
on w and yields the claimed pair of representations at 7p².

The theorem `A300362Sector.outer` uses the binary prime representation
argument from [@derek1403's proof of A352629](https://github.com/lefttosolve2/open-math-agents/blob/c16bc4a650/proofs/oeis-a352629.R1.H2.R1.H2.lean).

## Two remaining intervals

The [sector reduction](../../reductions/oeis-a300362.R1.H2.R1.H2.R1.lean)
separates the proved cases from the remaining obligation. Its first
child is independently useful because it constructs a second tuple
uniformly across infinitely many indices using seven polynomial
identities. The other child remains open.

For p ≡ 3 mod 8 prime, write p = u² + 2b². If 5 divides ub, the
near C formula stays valid down to 5u ≥ 6b. Use h = 5u − 6b and
l = 4b − u in its positivity certificate. This closes the whole gap
for that case. Otherwise the only remaining ranges are

| u/b modulo 5 | Remaining real interval for u/b |
| --- | --- |
| 1 or 3 | (14/11, 5/3) |
| 2 or 4 | (6/5, 11/7) |

The seventh construction uses the same roots as near C and a different
choice of the complementary coordinates. For residues 2 and 4 it
covers 11/7 ≤ u/b < 5/3. Its nonnegative variables are 7u − 11b
and 5b − 3u. For residues 1 and 3, exchanging (u,b) for (2b,u)
changes the residue to 2 or 4 and the slope to 2b/u. This covers
6/5 < u/b ≤ 14/11. For example, the new cases include p = 467
from (15,11), 1019 from (21,17) and 3307 from (43,27).
The pair (9,7) at p = 179 is still in the second interval.

Stock lint and the official checker accepted both staged files against
the parent in #295198. The checker reported only `propext`,
`Classical.choice` and `Quot.sound`. Recheck after each prerequisite
merges. The other prime-square families and squarefree cases remain.

## Reflecting the second coordinate pair

[Reflection.lean](Reflection.lean) proves **a(5(h² + 45t²)) > 1**
for natural numbers t > 0 and 0 ≤ h ≤ 6t. This gives infinitely many
indices, including the squarefree examples 305 and 905. It does not
assert that infinitely many of these indices are squarefree.

Set U = h² + 20th − 5t² and V = 2h² − 10th − 10t². For each sign take

    x = 80t² + 2U       y = 160t² − U
    z = 60t² ± 2V       w = 120t² ∓ V.

The two forms are x + 2y = (20t)² and z + 2w = 3(10t)².
The bounds −40t² ≤ U ≤ 160t² and |V| ≤ 30t² ensure nonnegative
coordinates. Both w values are even. The squared norm is

    50000t⁴ + 5(U² + V²) = 25(h² + 45t²)².

The reflection would fix the tuple only if (2h − 5t)² = 5(3t)²,
which would make 5 a rational square.

For 3 ∤ p, suppose u² + 5v² equals p or 2p with 0 < v ≤ u ≤ 5v.
Then **a(5p²) > 1**. Indeed, 3 divides uv by reduction modulo 3.
Taking k = uv/3 and H = |u² − 5v²| gives

    (u² + 5v²)² = H² + 45(2k)²,    H ≤ 12k.

Use (h,t) = (H,2k) in the first case. In the second H is even, so
use (H/2,k). The examples p = 29 and p = 7 both use u = 3, with
v = 2 and v = 1 respectively. Lean 4.33.1 verified both theorems
against merged parent 8423e5aacf with only `propext`, `Classical.choice`
and `Quot.sound`.

## Reflection away from multiples of five

[Shifted.lean](Shifted.lean) proves **a(1219s² + 2432sk + 1218k²) > 1**
for all nonnegative s,k with s+k positive. For example, (1,3) gives
the prime 19477. The previous reflected family only reached multiples
of five.

To recover the formulas put t = s+k, H = 3s−2k and D = 54t. Use

    n = (H² + D²)/5 + 634t²
    U + iV = (1 + 2i)((H + iD)² + 3170t²)/5.

The choice H ≡ −2t modulo 5 makes the divisions below exact.
Taking norms gives 5n² − U² − V² = (18t)⁴ + 9(30t)⁴ because
4·54²·634 = 18⁴ + 9·30⁴. Solve the two linear systems

    x + 2y = (18t)²       2x − y = U
    z + 2w = 3(30t)²      2z − w = ±V.

Expanding x, y, z and w/2 gives natural coefficients in s,k for
both signs. The two z values differ by 48t² + 88s² + 80sk > 0.

**No finite set of square classes suffices.** Given a bound B,
take t ≡ 4 modulo 5 divisible by every positive d ≤ B coprime to 5.
Start at 4 and multiply by the fourth power of each such d.
Set s = 1 and k = t−1. Then n = 5 + t(1218t−4) ≡ 2 modulo 5.
If n = d m² with d ≤ B, then d is coprime to 5 and divides t,
so d divides 5. This forces d = 1, impossible since 2 is a nonsquare
modulo 5. This proves unbounded squarefree parts. It does not show
that n itself is always squarefree or cover all squarefree inputs.

Lean 4.33.1 checked the prime example and both theorems against
reduction blob 8423e5aacf with automatic implicit arguments disabled.
The axiom reports for `pair` and `escape` list only `propext`,
`Classical.choice` and `Quot.sound`.

## Infinitely many squarefree indices in both reflected families

The following sieve argument extends the two Lean constructions on
paper. Each family supplies at least a constant times √X distinct
squarefree indices up to X, for all sufficiently large X.

* In Reflection take h = 1 and t = 2j. The index is 5(1+180j²).
  It suffices to sieve F(j) = 1+180j² since it is 1 modulo 5.
* In Shifted take s = 1 and k = t−1. The index is
  F(t) = 1218t²−4t+5. Restrict t to 4 modulo 5, so F(t) is 2 modulo 5.
  Also require t to be zero modulo each prime other than 5 dividing
  2·1218·24344. The discriminant is −24344. These congruences define a
  progression by CRT. On it F is a unit at every excluded prime.

For the first polynomial, primes dividing twice the leading coefficient
or the discriminant are 2, 3 and 5, all excluded automatically. For the
second, substitute the progression and use its positive integer
parameter j. In either case all other primes p are at least 7. There
are at most two roots modulo p, both simple if present. Each lifts
uniquely modulo p² by expanding F(j+hp) modulo p².

Among the first Y parameters the total number lost to prime squares is
at most

    2Y ∑_{m≥7} 1/m² + 2π(CY) ≤ Y/3 + o(Y).

Here C is fixed since F is quadratic. For the error term, primes in
(t,2t] divide the central binomial coefficient collectively, so their
logs sum to at most t log 4. Summing dyadically gives O(Y) for the sum
of logs up to CY. Primes above √Y each contribute at least (log Y)/2,
and at most √Y primes lie below that cutoff. This proves the claimed
error estimate. Both index sequences are strictly increasing, giving
the asserted bound on distinct values.

**A gap that survives both constructions.** Every prime congruent to
1 modulo 17 escapes both. The first form is divisible by 5. For the
second, writing Q for the binary form in s,k gives

    4·1219 Q = (2·1219s + 2432k)² + 24344k².

Modulo 17 the right side is a square, while 4·1219 is a nonsquare.
There are infinitely many such primes. Given any finite list, take M
divisible by 17 and every listed prime. Any prime divisor of
1+M+⋯+M^16 is new, differs from 17 and gives M order 17, since
M congruent to 1 would give sum 17 modulo that prime. Thus squarefree
H2 still requires another construction.

## A second reflection and a limitation of binary forms

[SecondReflection.lean](SecondReflection.lean) gives two distinct tuples at

    n = 1353s² + 2710sk + 1362k²,    s ≥ 0, k > 0.

In the shifted construction take t = s+k, H = −2s−7k, D = 54t,
replace 634 by 769 and 3170 by 3845, and negate both U and V.
Now 4·54²·769 = 36⁴ + 9·30⁴. The roots are 36t and 30t.
The two z values differ by 264s² + 448sk + 192k².

For s = 25+170j and k = 1 the index is

    F(j) = 39101700j² + 11961200j + 914737.

It is 2 modulo 5 and 1 modulo 17, so both previous families miss it.
The first value 914737 is prime. Infinitely many of these indices are
squarefree. Here is a separate counting argument. The discriminant is
−4·6761·170², with 6761 prime. The primes 2, 5 and 17 never divide F.
A square of 6761 cannot divide F by completing the square and using the
exact valuation of the discriminant. Every other prime has at most two
roots modulo its square, since each root modulo the prime is simple
(including the linear case). For 0 ≤ j < Y the total excluded is at most

    2Y ∑_{m≥3} 1/m² + 2π(CY) ≤ 8Y/9 + o(Y)

for an absolute C, by the integral test and the prime counting estimate
above. The argument for squarefreeness is separate from the Lean identities.

**Why adding finitely many more binary forms cannot finish H2.**
For any finite list of positive definite integral binary quadratic forms,
choose a distinct odd prime for each form at which its discriminant is
a nonsquare and its leading coefficient is a unit. Such primes exist by
quadratic reciprocity and Dirichlet's theorem (use primes congruent to
−1 modulo eight times the product of the absolute discriminants and
leading coefficients). At its chosen prime each form can vanish only
when both arguments vanish, so every represented multiple of the prime
is divisible by its square. The product of the chosen primes is therefore
squarefree and missed by the entire list. Take the primes arbitrarily
large to avoid the finite exceptions. Even allowing arbitrary square
multipliers does not fix this obstruction. A uniform approach needs
varying forms or a different construction.

## Two independently varying roots

[Residual.lean](Residual.lean) gives a sufficient criterion that avoids
a fixed finite list of binary forms. Choose h,k with 5 ∤ h and 5 ∣ k.
Write A = h², B = 3k². Require

    5n² = A² + B² + 4R,    16R ≤ min(A²,B²),
    R = u² + v²,    u,v > 0.

Then a(n) > 1. Modulo 5 one of u,v is zero and the other is ±A.
Swap the coordinates if necessary so v is the multiple of 5.
Choose the sign of U = ±2u to make A+2U divisible by 5. Either
sign of V = ±2v gives a tuple

    (A+2U, 2A−U, B+2V, 2B−V) / 5.

The size bound ensures nonnegativity. The last coordinate is even,
the norm identity is exact, and changing the sign of V changes z.

Run `CAP_GB=1 scripts/capped.sh python3 problems/a300362/residual.py`.
The scan uses the sum of two squares theorem and discards square R
to guarantee both coordinates are positive. Of 75000 positive n ≤ 100000
with 4 ∤ n, 73369 pass this stricter test. The last miss is 13789.
This is computational evidence for the criterion, separate from the
Lean implication. A miss does not establish a failure of multiplicity.
The open step is uniform existence of the two roots and a suitable R.
The [two squares and three biquadrates result](https://www.math.purdue.edu/~twooley/publ/wp2sq3biq.pdf)
has an extra fourth power and does not provide this restricted representation.

## Million-index check and a polynomial obstruction

An independent C++ scan found exactly the same 1631 misses among the
750000 positive indices through one million outside multiples of four.
The last was 13789. In residue order 0 through 15 the miss counts were
0, 137, 131, 129, 0, 133, 135, 126, 0, 140, 152, 141, 0, 145, 140, 122.
The four zeros are skipped residues. Counts below are of admissible
(h,k) pairs with nonsquare R, irrespective of how many sums of two
squares give that R.

| n | Pairs | Minimum R |
| ---: | ---: | ---: |
| 13789 | 0 | — |
| 13790 | 6 | 258341 |
| 100001 | 34 | 65820061 |
| 999999 | 356 | 45935181 |
| 1000001 | 276 | 378820921 |
| 2000003 | 518 | 165718681 |
| 5000005 | 1275 | 1899969461 |
| 9999999 | 2528 | 374594301 |

Reproduce from the repository root with

```sh
g++ -std=c++17 -Wall -Wextra -O3 problems/a300362/scan.cpp -o /tmp/a300362-scan
CAP_GB=1 scripts/capped.sh /tmp/a300362-scan
```

The following obstruction is on paper. One tempting route is to take
n = Q, a positive definite rational quadratic form in at least three
variables, and seek linear forms h,k and quadratic forms U,V over the
rationals satisfying

    U² + V² = 5Q² − h⁴ − 9k⁴.

This would include any polynomial construction of tuples with linear
square roots, by taking U = 2x−y and V = 2z−w. It is impossible unless
both roots vanish identically.

Take a nonzero rational direction in the common kernel of h,k.
Complete the square along it, so Q = aZ²+C with a positive rational
and C positive definite on a complementary space. Write (U,V) as
AZ²+BZ+D with A a constant vector, B linear and D quadratic on the
complement. The cubic and linear coefficients give A·B = D·B = 0,
and A·A = 5a². If B vanishes identically, then A·D = 5aC, violating
Cauchy–Schwarz wherever h⁴+9k⁴ is positive. Otherwise, over the
rational function field, D is parallel to A. Writing D = A S/a
gives a rational-coefficient quadratic form S, since A is constant.
Hence

    5(C−S)(C+S) = h⁴ + 9k⁴.

For independent h,k the right side is irreducible over the rationals.
Indeed X⁴+9 has no rational root. A monic quadratic factorization
(X²+bX+c)(X²−bX+d) forces cd=9, c+d=b² and b(d−c)=0.
Neither b=0 nor c=d is possible over the rationals. Homogenizing
and adjoining the extra variables preserves irreducibility.
For dependent roots the right side is a nonzero constant times the
fourth power of a single linear form. Both quadratic factors must
then be multiples of its square, contradicting positive definiteness
of C in dimension at least two.

The obstruction leaves piecewise and nonpolynomial choices of roots
open. Search coverage alone gives no uniform existence theorem.
