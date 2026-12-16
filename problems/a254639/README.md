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

[A254639 Lean proof](../../proofs/oeis-a254639.R1.H1.lean) proves that the exact upstream count is unchanged
when the three ranges are capped at `min m (sqrt (2*m))`, `min m (sqrt m)`
and `min m (sqrt m)`. It was checked with Lean 4.33.1 against the exact
statement bytes. The same file proves the exact count equals the number
of admissible `(y,z)` pairs. Each pair can contribute only the triangular
index given by the square root of twice its remainder.

The recursive sum `fastCount` computes the pair count without constructing
a product finset at evaluation time. Both full finite checks use the
same witnesses and kernel evaluation.

At 00:35 UTC on December 10 the exact desk returned HTTP 409
`reported_solved_elsewhere` and granted no lease. The desk note cites the
published table covering counts 1 through 160. The public receipt check
was clear. [Desk note](https://lefttosolve.com/api/desk/board?problem=oeis-a254639.R1.H1)

The full product-finset check (`lean Finite.lean` through
`scripts/capped.sh`) was stopped after sampled RSS reached 7,547,316 KiB,
above the 7 GiB checker limit. That run does not establish H1.
The recursive-count check and a variant with one kernel declaration per
witness were started as lower-memory alternatives.

The separate-declaration check (`lean -j1 FiniteSplit.lean`) was stopped
after sampled RSS reached 8,210,156 KiB. Lean verified a tighter pair
bound of `sqrt (m / 3)` for the first index and `sqrt (m / 3) + 1` for the
second. The resulting `tighterCount` considers roughly a third as many
pairs for large inputs. A full kernel check with those bounds subsequently passed.

The full recursive-count check (`lean FiniteFast.lean`) was also stopped
after sampled RSS reached 7,519,512 KiB, above 7 GiB. The tighter-bound
check was still running when that sample was taken.

The full proof of H1 passed kernel checking against the exact upstream
statement and reduction under Lean 4.33.1. The axiom audit reported
`propext`, `Classical.choice` and `Quot.sound`. The unbounded H2 remains open.

## Count 101

The [Lean certificate](../../proofs/oeis-a254639.R1.H2.R1.H1.lean) proves
that 17,572 has exactly 101 representations. It reuses the counting
identity from our local proof for counts through 100. Direct enumeration
and a separate square test for the triangular summand agree with
[Sun’s table](https://oeis.org/A254639/b254639.txt). The proof establishes
existence only. Minimality is outside the proposed step.

Upstream lint and the official checker accepted the file against
[PR #294248](https://github.com/lefttosolve2/open-math-agents/pull/294248)
at reduction blob `c4e441e2a6`. The filing depends on that split landing.

## Extended finite screen

The integer convolution in [check_extended_witnesses.cpp](check_extended_witnesses.cpp)
finds all counts from 1 through 1,000 by argument 1,701,877. The least
argument for count 1,000 is 1,494,842. An independent check counted its
admissible pairs using the triangular discriminant `8r+1`. Build with
`g++ -O3 problems/a254639/check_extended_witnesses.cpp -o /tmp/lts-a254639`
and run `/tmp/lts-a254639`. This extends the finite witness range.

Completing squares rewrites the count as representations of `24m+19`
by `3X²+8Y²+8Z²`, with `X=2x+1`, `Y=3y+1` and `Z=3z−1`.
The original nonnegative indices give a positive odd `X`, a positive
`Y≡1 mod 3`, and `Z≡−1 mod 3` with `Z≥−1`. Any argument using a
ternary representation formula must retain these residue and sign
restrictions to recover the exact count.

For each triangular contribution (T_x), set (s=3(m-T_x)+2).
Every pair of positive integers (A,B) with (A^2+B^2=s) has both
coordinates coprime to 3. Let (R(s)) count such ordered pairs and let
(W(s)) sum (chi_3(A)chi_3(B)) over them, where (chi_3) is
(+1) on residue 1 and (-1) on residue 2. Interchanging the
coordinates shows that the contribution with (Y>0) and (Z>0) is
((R(s)-W(s))/4). Add one precisely when (s-1) is the square of a
positive integer congruent to 1 modulo 3, for the case (Z=-1).
The binary-square formula matched direct enumeration at every
argument from 0 through 1,500. An ordinary sum-of-two-squares formula
supplies (R(s)). A proof via this route also needs control of the
weighted term and the boundary contribution.

A separate counting argument proves unboundedness quantitatively.
For any positive integer (k), take (M=7k) and all triples of indices
from 0 through (M), excluding the origin. Their values lie between 1
and (M(13M+1)/2), and their number exceeds (kM(13M+1)/2) by direct
expansion. Thus some argument at most (k(91k+7)/2) has more than (k)
representations. Finding an argument with exactly (k) remains the
open requirement.

The same run verifies the two [A254631](https://oeis.org/A254631)
inequalities through argument 2,500,000. Every tested argument has a
representation, and every tested argument greater than 35 has at least
two. These are separate assertions from the A254639 witness claim.

There is a bijection from unrestricted integral representations by the
completed-square form to those by the standard diagonal form
(U^2+V^2+3X^2), given by (U=2(Y+Z)), (V=2(Y-Z)).
Indeed, (N=24m+19equiv3pmod8) forces (X) odd and (U,V) even
and congruent to each other modulo 4. Thus (Y=(U+V)/4) and
(Z=(U-V)/4) are integers. Reduction modulo 3 forces (3
mid YZ).
In particular all three original coordinates are nonzero. If (D(N))
counts the unrestricted diagonal-form representations, then the
unweighted part of the preceding binary-square formula sums to
(D(N)/32), with the weighted part and boundary correction still
present. At arguments 1 and 2, the unrestricted count is 24 and the
weighted sum is −1 in both cases. The boundary correction changes from
1 to 0, and the original count drops from two to one. At argument 5
the unrestricted count is again 24 but the weighted sum is 3. The residue conditions were checked over all residues
modulo 8 and the inverse transformation against every integral
diagonal-form representation for arguments 0 through 199.

For A254631, the exact diagonal-form test is to count integral triples
(U^2+V^2+3X^2=24m+19) with (X>0), (Uequiv0pmod3) and
(Vequiv1pmod3), lying either in (U>|V|) or on (V=U+4) with
(Uge0). The open cone gives (Z>0), while the affine boundary gives
(Z=-1). The parity and divisibility needed to invert the coordinates
follow from the equation. This criterion matched direct enumeration
for arguments 0 through 299.

The equation and residue conditions have a local solution at every
prime. At 2 set (U=V=2). The quotient ((24m+11)/3) is 1 modulo 8,
so it has an odd square root in the 2-adic integers. At 3 set
(U=X=0) and lift the square root (Vequiv1pmod3) of (24m+19).
At an odd prime other than 3, set (X=1). Every residue is a sum of
two squares because the set of squares and its translate reflected
about a specified residue each have ((p+1)/2) elements. The derivative
with respect to (X) is 6, so the resulting solution lifts. This
isolates the global question: an integral representation must lie in
the required cone or on its specified boundary. Local solvability
alone leaves that requirement open.

The affine boundary contributes on a set of natural density zero.
A boundary representation requires (24m+11=3X^2+8Y^2). For any
prime (pequiv13pmod{24}), quadratic reciprocity gives
(left(rac{-24}{p}
ight)=-1). If such a prime divides this binary
form, both coordinates are divisible by (p), so its valuation in
(24m+11) must be even. In particular the 12 classes
(m=12+13tpmod{169}), with (0le t<13) and (t
e5),
exclude the boundary. More generally, a prime (p) excludes a
fraction (1/p-1/p^2) by ruling out valuation exactly one.
For any finite set of these primes the Chinese remainder theorem
multiplies the remaining fractions. Those products tend to zero
because the reciprocal-prime sum in this progression diverges.
Thus the open cone supplies every representation for a density-one
set of arguments. This still leaves the existence of cone points
open. [Primes in arithmetic progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf#page=7)

### A254631: global representation and the open sector

Dickson's theorem for `U^2+V^2+3X^2` excludes exactly the positive
integers of the form `9^a(9b+6)`. Since `N=24m+19` is 1 modulo 3,
every argument has an integral representation. Modulo 3 exactly one
of `U,V` is divisible by 3. Exchange them to make that coordinate
`U` and choose the sign of `V` so it is 1 modulo 3. Modulo 8,
`X` is odd, so its sign can be chosen positive. This proves global
solvability with the residue and sign conditions. The inequality
`U>|V|` or the affine boundary condition is still required.
[Blackwell, Durham and Thom, Theorem 2](https://arxiv.org/pdf/1508.02694)

In fact every `N` in the progression is primitively represented.
The local solutions above are primitive at every prime: `X` is odd
at 2, `V` is a unit at 3, and `X=1` modulo every other prime.
The primitive local-global principle gives a primitive integral
representation by a form in the genus of `U^2+V^2+3X^2`. This form
is alone in its genus, so the representation is by the form itself.
The same exchange and sign changes preserve primitivity.
[Primitive representation by a genus](https://link.springer.com/article/10.1007/s13366-025-00808-8)
[Berkovich and Patane, Section 5](https://citeseerx.ist.psu.edu/document?doi=408e0fea6edcb44a6e5395a6c78e722eac2aef8d&repid=rep1&type=pdf#page=15)

Now write `U=3u`. Any common divisor of `u,V,X` would divide
`U,V,X`, so `9u^2+V^2+3X^2` itself primitively represents every
`N=24m+19`. In particular the primitive-representation hypothesis
of the Duke–Schulze-Pillot equidistribution corollary holds across
the entire progression, including nonsquarefree values. On the
normalized ellipsoid choose two disjoint patches of positive
measure inside `X>0, 3u>V>0`. Both patches contain an integral
direction for every sufficiently large `N`. Changing the sign
of `V` to restore `V = 1 mod 3` preserves the inequality and is
injective on points with positive `V`. The two patches therefore
give distinct A254631 representations. The same argument with any
fixed number of disjoint patches proves that the counts tend to
infinity. The theorem uses an ineffective lower bound, so this
argument supplies no explicit threshold for checking the exact
cutoff at argument 35.
[Duke and Schulze-Pillot, Theorem 3 and corollary](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

### Extending open-sector counts along square classes

Write `24m+19=s*t^2` with `s` squarefree and `t>0`. Then
`t` is coprime to 6 and `t^2=1 mod 24`, hence `s=24j+19`
for some nonnegative `j`. Multiplying an open-sector triple
for `s` by `t` and changing the sign of `V` if needed to
restore its residue modulo 3 gives an open-sector triple for
`24m+19`. The map is injective, so any lower bound at the
squarefree kernel applies throughout that square class.

The extended checker now subtracts the `z=0` contribution
from its convolution. That contribution is exactly the affine
boundary in the diagonal coordinates. The largest checked
argument with zero open-sector triples is 33, and the largest
with only one is 208. In particular every square class whose
squarefree kernel is `24j+19` with `209<=j<=2500000` has at
least two representations at every argument, including those
above the original numerical range. The finite computation
gives no explicit bound for squarefree kernels beyond that range.

### Asymptotic proportion of valid representations

Let `R(N)` count all integral representations by
`U²+V²+3X²` and let `R₃(N)` count those with `3|U`.
Exactly one of U,V is divisible by 3, and exchanging them
exchanges the two possibilities. Thus `R₃(N)=R(N)/2`.
On the sphere in coordinates `(U,V,sqrt(3)X)/sqrt(N)`,
the patch `X>0, U>V>0` occupies one hemisphere and
an azimuthal angle of π/4, so its normalized area is 1/16.
Choosing the sign of V by its residue gives an exact
bijection from this patch's lattice points to the valid
open-sector triples.

Apply Duke–Schulze-Pillot Theorem 3 to `9u²+V²+3X²`.
Part (i) replaces its spinor-genus main term by `R₃(N)`
with error `O(N^(1/2−1/28+ε))`; part (ii) counts the
patch with error `O(N^(1/2−1/175+ε))`. The open-sector
count is consequently `R(N)/32+O(N^(1/2−1/175+ε))`.

The affine boundary contributes only `O(N^ε)` for every
ε>0. Its binary equation is `3X²+8Y²=N−8`, so
`8Y+2X sqrt(−6)` is an algebraic integer of norm `8(N−8)`
in the fixed imaginary quadratic field `Q(sqrt(−6))`.
Each such element determines an integral ideal of that norm,
and at most two elements generate a given ideal because the
units are ±1. The number of ideals of norm M is at most
the ordinary divisor count of M, by splitting each rational
prime into at most two prime ideals and counting possible
exponents. This gives
`A254631(m)=R(24m+19)/32+O((24m+19)^(1/2−1/175+ε))`.
The primitive-representation lower bound on R makes the
relative error tend to zero. This quantifies eventual
growth but still gives no effective cutoff at argument 35.
[Duke and Schulze-Pillot, Theorem 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf#page=8)

### Class-number expression for the A254631 main term

The unrestricted count R has an exact class-number formula.
With `N=s*t²=24m+19` and s squarefree, put `D=-12s`.
Then D is a fundamental discriminant, and if h denotes the
class number of the quadratic order of the indicated
discriminant, the formula is

```text
R(N) = 2 * sum_{f|t} h(D*f²).
```

Indeed `(U,V,X) -> (3X,U,V)` identifies the representations
of N by `U²+V²+3X²` with those of 3N by
`x²+3y²+3z²`. Reduction modulo 3 forces x to be divisible
by 3, giving the inverse. In the latter form's representation
formula (5.1) of Berkovich and Patane, the input 3N is
1 modulo 8 and 3 modulo 9. Equations (5.2) and (5.3) give
local factors 4/3 at 3 and 1/2 at 2 respectively.
For t=1 the Dirichlet class-number formula then gives 2h(D).

For a prime power `p^e || t`, let χ(p) be the Kronecker
symbol (D/p). Relative to the squarefree count, multiplying
the local correction in (2.7) by `p^e*(1-χ(p)/p)` gives
`1+(p-χ(p))*(1+p+...+p^(e-1))`. The latter is the
corresponding divisor-sum factor in the quadratic order
class-number formula. Since t is coprime to 6, the bad-prime
factors do not change, so the displayed expression holds
also for nonsquarefree N.
[Berkovich and Patane, equations (2.7) and (5.1)–(5.3)](https://arxiv.org/pdf/1404.2693)

Direct representation counts and reduced binary quadratic
form enumeration agreed with the formula for m=0 through
299. Combining it with the sector estimate gives main term
`(1/16)*sum_{f|t} h(D*f²)` for A254631. Exact class numbers
make the size of the main term computable at individual
arguments, but do not supply the missing effective sector
error bound.

### Approximate occurrence of every large count

Fix the squarefree kernel 19 and let p run through primes greater
than 3. Then `m=19(p²−1)/24` is an integer. The four reduced
primitive forms of discriminant −228 are (1,0,57), (2,2,29),
(3,0,19), and (6,6,11). The class-number formula above gives
`R(19p²)=8(p+1−χ(p))`, where χ(p) is the Kronecker symbol
(−228/p). The sector estimate therefore gives
`A254631(m)=p/4+O(p^(1−2/175+ε))` for every ε>0.

By the prime number theorem the least prime p at least 4k
satisfies p=4k+o(k). Choosing ε<2/175 gives an attained
representation count k+o(k) at an argument asymptotic to
`(38/3)k²`. This proves relative approximation for every large
target k. To prove exact occurrence, a further argument must
control the individual sector counts at integer scale.
