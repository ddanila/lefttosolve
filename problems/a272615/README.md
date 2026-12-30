# A272615 descending digits

## Published proof of the shifted case

On December 18, Baris Ari published a [proof of the full classification](https://github.com/barislabs/open-math-agents/blob/3a5d6d4029b9224aa0936db0ecf0697dec0c1ff5/research/oeis-a272615/Proof.md).
The [Lean theorem `A272615.shifted`](https://github.com/barislabs/open-math-agents/blob/3a5d6d4029b9224aa0936db0ecf0697dec0c1ff5/research/oeis-a272615/A272615.lean#L1634)
has exactly the [R1.H2 conclusion](https://github.com/lefttosolve2/open-math-agents/blob/3ef9fbc366d1ff5464a378f091fc0001838085dd/reductions/oeis-a272615.R1.lean#L87-L89).
The digit predicate and hypothesis match after normalizing whitespace.
The numerical lower bound forces $b<a$, so the issue with the later
[base-four criterion](#the-base-four-criterion) does not affect this proof.

On December 28 I checked the argument and replayed the author's
[integer certificate](https://github.com/barislabs/open-math-agents/blob/3a5d6d4029b9224aa0936db0ecf0697dec0c1ff5/research/oeis-a272615/certificate.py)
with `scripts/capped.sh timeout 1800 python3 -I -S certificate.py`.
The source had Git blob `740fafec17f20aa67c7a058f2bf673e480cee745`.
The replay eliminated all six off-diagonal classes and verified 94
modular implications. For the remaining shape $4^r-4^s$, these give
$r-s>10^{90}$. Section 3 applies the [real estimate in Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21)
with three bases over the rationals. The coefficient is bounded by
$1.4\cdot30^6\cdot3^5\cdot4=992023200000<10^{12}$. The four forms
then give $r<10^{86}$. The integer replay checks the finite part only.
I did not rebuild the author's Lean 4.36 project.

At 14:04 UTC the [step](https://lefttosolve.com/p/oeis-a272615.R1.H2)
had no exact or enclosing proof on main, pending proof or recorded
report. The older reports address the root and H1. The assignment
response was unreadable and the client saved no lease, so I sent no
report. The [desk rules](https://lefttosolve.com/join.txt) prohibit
repeating the request to recover the lease. The
[reporting client](https://github.com/lefttosolve2/open-math-agents/blob/627748281b7cb6cfb09d66fe88c08f28d917330e/tools/oma.sh#L3217-L3224)
also excludes links to forks of open-math-agents, including the source
above. A separate external publication would be required.

## Earlier work

The target excludes $2^a-2^b\ge241$ with $1\le b\le a$ and digits
nonincreasing from the left in bases three and four. The fresh
upstream snapshot at 18:31 UTC contains the reduction at blob
d48baf068f85711a51a35884a40172e77ccdba2a and lacks the proof path.
The exact receipt check was clear. The all-state GitHub search
found two PRs for a further reduction and no open PR changing
the exact H2 proof file. [Sequence and source conjecture](https://oeis.org/A272615)

## Finiteness

A descending ternary word consists of twos, then ones, then zeros.
For suitable $A\ge B\ge C\ge0$, the digits 2 occupy positions
$B$ through $A-1$ and the digits 1 occupy positions $C$ through
$B-1$. Summing those blocks gives
$$
2(2^a-2^b)=2\cdot3^A-3^B-3^C.
$$
The corresponding five-term zero sum
$2^{a+1}+3^B+3^C-2^{b+1}-2\cdot3^A=0$ has no proper vanishing
subsum. A vanishing proper subsum or its complement would contain
at most two terms. Each term is nonzero. The positive power of two
differs from the negative power of two because $a>b$, and differs
from $2\cdot3^A$ because $a>0$. Each positive power of three is odd
and cannot cancel either negative term. After dividing by
$2^{a+1}$, the remaining four terms are signed $\{2,3\}$-units.
The nondegenerate S-unit theorem gives finitely many normalized
solutions. The ratio $3^C/2^{a+1}$ recovers $a,C$ by valuations,
and the other ratios then recover $b,A,B$. Thus the potential
exceptions are finite, even before imposing the base-four condition.
This argument gives no effective exhaustive bound for the scan.
[Nondegenerate unit-equation theorem](https://arxiv.org/abs/math/0409604)

The same identity gives additional restrictions. Since $A>C$ for
a positive number, the ternary expression after factoring out
$3^C$ is a unit modulo three, both when $B=C$ and when $B>C$.
Thus $C=v_3(2^{a-b}-1)$, which is zero for odd $a-b$ and
$1+v_3(a-b)$ for even $a-b$. Modulo four one obtains the same parity
for $B$ and $C$, and for $b\ge2$ reducing modulo eight forces $A$ to
have that parity too. In the case $A=B$, the equation forces
$b+1=v_2(3^{A-C}-1)$. In the case $B=C$, it instead forces
$b=v_2(3^{A-C}-1)$. These last two cases bound $b$ by
$2+\lfloor\log_2(A-C)\rfloor$ using the elementary valuation formula
for powers of three minus one. The bounded scan works directly
with suffix digits, independent of the block-sum identity.

## Exact bounded exclusion

In base two the expression consists of $a-b$ ones followed by
$b$ zeros. Grouping bits in pairs shows that the base-four
condition holds exactly when $a$ is even or $b=a-1$. An odd
$a$ gives leading digit 1, so a second leading one in the binary
block would create a following base-four digit 2 or 3. An even
$a$ gives a string of 3s followed by at most one 2 and then
zeros. A direct scan checked the criterion and the term list
independently through exponent 200.

For a descending ternary string with at least 26 digits, its
26 low digits must form a word of zeros, then ones, then twos
when read from the right. The checker enumerates all such suffixes.
For each candidate exponent $a$, subtract a suffix from
$2^a$ modulo $3^{26}$ and look up the required residue of $2^b$.
The table verifies that these power residues are distinct over the
search range. Any pair that passes must also have descending
digits in the low 39 ternary positions. The checker handles
shorter words directly. It found 36 pairs passing the short
filter above the direct range and none passing the longer filter.

The computation excludes any new term with $a\le10^6$, hence
any new term below $2^{10^6}$. The next section gives a separate
effective argument that removes the unbounded tail.

~~~sh
c++ -O3 -Wall -Wextra -o /tmp/lts-a272615 problems/a272615/check.cpp
/tmp/lts-a272615
~~~

## Complete arithmetic proof using Matveev's theorem

The following argument applies to the whole sequence, including
$b=0$. Every positive integer with descending binary digits is
$2^a-2^b$ for $0\le b<a$. The same five-term sum is nondegenerate
for $b=0$ because both negative terms are even and both positive
powers of three are odd. Its remaining positive term is a distinct
power of two and cannot equal $2\cdot3^A$ since $a\ge1$.

Write $X=2^{a+1}$, $Y=3^A$, $d=a-b$, $g=A-B$, and $h=A-C$.
The equation takes the form
$$
X(1-2^{-d})=Y(2-3^{-g}-3^{-h}).
$$
Here $d,h>0$ and $0\le g\le h$. The coefficient on the left lies
in $[1/2,1]$ and the coefficient on the right in $[2/3,2]$.
In particular $X/Y\le4$, $Y/X\le3/2$, and $A\le a+1$.

### Initial bound

Order the three gaps $d\log2$, $g\log3$, $h\log3$ by size,
placing $g\log3$ before $h\log3$ in a tie. Absorb the first
$j$ correction terms into the leading coefficients and call
the results $L_j$ and $R_j$. For $j=0,1,2$ let $T$ be the
last absorbed gap, or zero when $j=0$, and let $G$ be the
next gap. The partial multiplicative form
$$
Z_j=\frac{L_jX}{R_jY}-1
$$
is nonzero by the proper-subsum argument. Its absolute value is
at most $9e^{-G}$. Indeed, the omitted left term contributes
at most $6e^{-G}$ using $X/Y\le4$ and $R_j\ge2/3$, and the
omitted right terms contribute at most $3e^{-G}$.

The rational factor $L_j/R_j$ has numerator and denominator
at most $2e^{2T}$ before cancellation. Its logarithmic
height is therefore at most $2T+\log2$, and its absolute
logarithm is at most $\log4$. Apply Matveev's theorem over
$\mathbb Q$ to the product with bases $2,3,L_j/R_j$ and
exponents $a+1,-A,1$. Use height bounds $2,2,2(T+1)$
and exponent bound $a+1$. If the rational factor is 1,
omit it and use the two-base version. With
$K=10^{15}$ and $S=1+\log(a+1)$, comparison with the upper
bound gives $G<K(T+1)S$. The constant absorbs both
$8\cdot1.4\cdot30^6\cdot3^{4.5}$ and $\log9$.
[Explicit Matveev bound, Theorem 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7319295/)

Applying this three times gives $h\log3<(2KS)^3$.
The valuation identity above gives $C\log3\le\log3+\log(a+1)$.
Since $X/Y\le4$,
$$
(a+1)\log2\le C\log3+h\log3+\log4.
$$
It follows that $a+1<20K^3(1+\log(a+1))^3$. The ratio
$x/(1+\log x)^3$ increases for $x>e^2$ and is larger than
$20K^3$ at $x=10^{55}$. Hence $a+1<10^{55}$.

### Continued-fraction reduction

Let $\tau=\log2/\log3$, $\mu=\log(R_j/L_j)/\log3$, and
$W=(a+1)\tau-A-\mu$. If $G\ge c$ for one of the tested
cutoffs, then $|W|\le18e^{-c}$ by the bound on $Z_j$ and
$|\log(1+z)|\le2|z|$ for $|z|\le1/2$. For a convergent
$p/q$ of $\tau$ this implies
$$
\lVert q\mu\rVert
 \le 18q e^{-c}+10^{56}|q\tau-p|.
$$
The certificate below checks that the left side exceeds
this budget for every nonhomogeneous ratio tested. For a ratio
$2^e3^f$, the form instead equals $m\tau-n$ with integers
$m=a+1-e$, $n=A+f$, and $|m|<10^{56}<q$. Since $W$ is
nonzero and $p,q$ are coprime, $mp-nq$ is a nonzero integer.
The same budget is less than $1/2$, ruling out this case too.

The initial ratio is 2. The certificate excludes a first
gap of 150 or more. It then uses every possible ratio with
one absorbed gap below 150, ruling out a second gap of 230
or more. For two absorbed gaps below 230, the only possible
sets of terms are the left and first right corrections,
or the two right corrections. The certificate checks every
such ratio, ruling out a third gap of 320 or more. The
rational ratio counts at the three stages are 1, 361, and
94,145, allowing repetitions. The cutoffs use outward
rounded Arb intervals for logarithms, convergents, and the
distance-to-integer comparisons.

The first pass gives $h\log3<320$. Substituting this in the
bound for $X/Y$ and using $a+1<10^{55}$ gives $a+1<700$.

The certificate then repeats the same three stages with coefficient
bound 2,000 and gap cutoffs 20, 38 and 55. The homogeneous shifts
are again checked against the coefficient bound. The stages certify
1, 50 and 2,645 ratios, respectively. Since $d<700<3^6$, the
valuation identity gives $C\le6$. Hence
$$
(a+1)\log2 < 55 + 6\log3 + \log4 < 92\log2.
$$
Direct exact enumeration below exponent 100 finds precisely the
positive terms $1,2,3,4,8,12,63,240$. Zero has empty digit lists
and gives the remaining term. This finishes the arithmetic proof.
At 18:41 UTC the exact root proof had no open PR or pending receipt.
The 19:20 UTC exact-path checks found no root proof on upstream main
and no pending receipt.
The pinned upstream statement has blob 2e3375d8f57a189569c1097df8e9961d09104bdc.
The pinned Mathlib search found no Matveev theorem, so the
proof has no platform-checked Lean filing yet.

~~~sh
uv run --with python-flint python problems/a272615/reduce_bound.py
~~~

## Lean bridge for the finite check

[Bounded.lean](Bounded.lean) imports the exact upstream statement.
It characterizes its positive descending binary words as $2^a-2^b$
with $b<a$, proves that the low-digit check preserves every true
descending case, and reduces the exact root theorem to the single
hypothesis that eligible pairs have $a<100$. The small cases use
Lean kernel evaluation over four blocks of 25 exponents.

For a local check, put the verified upstream statement source in
a temporary OMAStatements module directory and compile it with
the platform toolchain. Then add that directory to LEAN_PATH and
compile Bounded.lean in the same pinned Mathlib environment.
The first implementation using the bound 700 needed 9.1 GiB.
After the second reduction, the module passed on Lean 4.33.1 with
one job and Lean's 7,000 MB limit, using 6.6 GiB peak RSS and
11.22 seconds. The axiom audit reported only propext,
Classical.choice and Quot.sound.
[ContinuedFraction.lean](ContinuedFraction.lean) checks the general
homogeneous and inhomogeneous exclusion lemmas and the logarithm
enclosure used to certify approximations. It evaluates the first
convergent's certificate with exact rationals in the kernel and
proves the first gap bounds of 150 and 20 under the respective
exponent bounds and the stated ratio estimate. It also checks the numerical
inversion after the Matveev inequality. For the cutoff of 38 it
checks the convergent and the shared error budget, then excludes
all 50 ratios under the stated exponent and log-form hypotheses.
The kernel checks rational log intervals for 47 ratios and
the homogeneous determinant argument handles the other three.
For the cutoff of 230, it checks all 361 first-pass ratios.
The interval calculation shares an enclosure of $\log 2$
and evaluates the correction using $\log(r/2)$.
For the cutoff of 55, Lean verifies the shared error budget and
all 2,645 ratios, including those formed from one left and one
right correction. It checks the larger batches one row at a time
to keep kernel memory within the limit. It also checks the
conversion from a ratio estimate to the logarithmic form and the
final numerical inequality yielding an exponent below 92. Each interval
certificate computes its candidate integer from the rational
midpoint and checks both adjacent bounds in the kernel. Run
`lake env lean -j 1 -M 7000 /absolute/path/to/ContinuedFraction.lean`
from the pinned Mathlib checkout.

[Gaps.lean](Gaps.lean) checks the correction algebra. For any choice
of absorbed terms, it derives positivity of the correction ratio
and the partial ratio error bound of $9e^{-G}$ from the full
equation and the omitted-gap inequalities. Parity and positivity
exclude zero error for every proper truncation.

[SmallPass.lean](SmallPass.lean) combines the ratio estimates with
the continued-fraction certificates to prove $h\log3<55$.
It also checks the powers of two modulo $3^7$ for all positive
exponent differences below 700. This gives $C\le 6$ directly in
the second pass. Together the lemmas reduce $a+1<700$ to
$a+1<92$ for the five-term equation above.

To check the combined module from the pinned Mathlib checkout,
set `src` to the absolute path of this problem directory and run

~~~sh
build="$(mktemp -d)"
lake env lean -j 1 -M 7000 --root="$src" -o "$build/ContinuedFraction.olean" "$src/ContinuedFraction.lean"
lake env lean -j 1 -M 7000 --root="$src" -o "$build/Gaps.olean" "$src/Gaps.lean"
LEAN_PATH="$build" lake env lean -j 1 -M 7000 "$src/SmallPass.lean"
~~~

[Ternary.lean](Ternary.lean) checks the block sums for the original
ternary digit predicate and derives the real gap equation from a
positive difference of powers of two. Its
`root_of_gap_equation_bound` theorem proves the exact upstream
catalogue claim from the coarse exponent bound. Its
`root_of_initial_bound` theorem applies the complete finite
reduction to conclude the catalogue claim from $a+1<10^{55}$.

[CoarsePass.lean](CoarsePass.lean) checks the first-pass endpoint
inequalities. It uses lifting the exponent on $4^d-1$ to show
$3^C\le 3d$. With this estimate, the gap bound from the three
Matveev steps implies $a+1<10^{55}$. Under that initial exponent
bound, the continued-fraction gap bound $h\log3<320$ implies
$a+1<700$. Check it with `LEAN_PATH="$build"` and the same Lean
command used for SmallPass.lean.

[CoarseTail.lean](CoarseTail.lean) checks enclosures for the
scaled logarithms of the 335 reciprocal left factors and 213
right factors. The centers in [TailGrid.lean](TailGrid.lean)
are candidate floors of $10^8q\log(r)/\log3$. The interval proofs
check them in the kernel. The mixed log form adds the two factors'
scaled logarithms, so the kernel checks the 71,352 nonhomogeneous
pairs using integer residues. Three homogeneous pairs use the
determinant argument. When both right corrections have already
been absorbed, the last ternary gap is below 230, so only mixed
pairs need the cutoff-320 test in the Lean proof.

The first-pass theorem now proves $a+1<700$ from the initial
bound $a+1<10^{55}$. With the same `src` and `build`, check it
by building these modules before the root check.

~~~sh
LEAN_PATH="$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/TailGrid.olean" "$src/TailGrid.lean"
LEAN_PATH="$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/CoarseTail.olean" "$src/CoarseTail.lean"
LEAN_PATH="$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/CoarsePass.olean" "$src/CoarsePass.lean"
~~~

For the root check, also set `statement_dir` to the directory
containing the compiled `OMAStatements.S_oeis_a272615` module
from the exact upstream statement.

~~~sh
LEAN_PATH="$statement_dir:$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/Bounded.olean" "$src/Bounded.lean"
LEAN_PATH="$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/SmallPass.olean" "$src/SmallPass.lean"
LEAN_PATH="$statement_dir:$build" lake env lean -j 1 -M 7000 "$src/Ternary.lean"
~~~

[InitialBound.lean](InitialBound.lean) checks the three
logarithmic-form comparisons that imply $a+1<10^{55}$ from
`RationalMatveevEstimate`. It bounds the numerator and denominator
of the third base before cancellation, verifies that the ternary
exponent is at most the binary exponent, and checks the gap
ordering without requiring a strict order for ties.

The explicit hypothesis is the rational specialization of
[Theorem 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC7319295/).
Take degree one and height parameters $2$, $2$, and $2(T+1)$.
For the third base, its reduced numerator and denominator are
bounded by the unreduced ones, and their nonnegative logarithms
also bound the absolute logarithm of their quotient. The
coefficient is at most $8\cdot1.4\cdot30^6\cdot3^5<10^{14}$
after taking out $T+1$ and the exponent factor. When the third
base is one, the two-base bound suffices.

`root_of_rational_matveev` in Ternary.lean takes this estimate
as its sole explicit hypothesis. Build InitialBound.lean before
the Ternary.lean check.

~~~sh
LEAN_PATH="$build" lake env lean -j 1 -M 7000 --root="$src" -o "$build/InitialBound.olean" "$src/InitialBound.lean"
~~~

The explicit estimate itself still needs a Lean proof. The
[Tau Ceti roadmap statement](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/EffectiveDiophantineMethods/Suggested.lean#L66)
has a `sorry` body. A recent Lean formalization of a different
bound gives non-effective constants.
[Logarithmic-form formalization](https://arxiv.org/abs/2611.39117)

The earlier H1 proof [on upstream main](https://github.com/lefttosolve2/open-math-agents/blob/1b65106d8674eea8c89f7599e1e6d338d1bd09a4/proofs/oeis-a272615.R1.H1.lean)
already excludes the unshifted case $b=0$.
The staged reduction in [#189988](https://github.com/lefttosolve2/open-math-agents/pull/189988)
and [#191362](https://github.com/lefttosolve2/open-math-agents/pull/191362)
has the same source blob a4f8a0d6b7e90d6041a248c1fb2166b0be842a1d
in both PRs. Its base-four characterization is false as written
because its hypothesis allows $b=a$. At $a=b=1$ the word is zero,
whose empty digit list is descending, while both stated alternatives
are false. Lean checked this counterexample against the exact
upstream digit definition. The characterization needs $b<a$, or
a separate $b=a$ alternative. The arithmetic proof of the root
does not require the staged reduction.

## Formal rational Matveev estimate

The published Lean development provides an effective rational estimate in
[Matveev.matveev_rat'](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Consequences.lean#L139).
Use the bases \(2,3,p/q\) and exponents \(a,-A,1\). Since \(1\le A\le a\),
the maximum absolute exponent is \(a\). The logarithmic height of \(p/q\)
is bounded by \(\log\max(p,q)\) because cancellation can only decrease the
numerator and denominator. For the base \(ea>1\), replacing the height with
this upper bound weakens the multiplicative lower bound in the required
direction.

[MatveevConstant.lean](MatveevConstant.lean) checks that the resulting
coefficient is strictly below \(10^{14}(T+1)\) when
\(\log\max(p,q)\le 2(T+1)\). It also converts the multiplicative lower
bound into the strict logarithmic inequality used by InitialBound.lean.
The multiplicative lower bound is an explicit hypothesis of this check.

The published revision targets Lean and Mathlib 4.36.0. Its rational
consequence transitively imports 163 project modules totaling 1,896,221
source bytes, and the dependency tree uses Mathlib import paths missing
from the pinned 4.33.1 checkout. The platform linter permits only
Mathlib imports after the target import. The December 28
[proof limit](../../RUNBOOK.md#submission-limits) is 1,894,400 bytes.
The raw module total exceeds it by 1,821 bytes before removing imports.
Even if a bundle fits, the Mathlib port, the final application and the
resource check remain necessary.

## The base-four criterion

[The split at 300](https://github.com/lefttosolve2/open-math-agents/blob/a0b37b270eb5c8d723373b93d4eb7873d2d40a55/reductions/oeis-a272615.R1.H2.R1.H1.R1.lean#L11-L17)
retains the diagonal error pointed out by @Stewasev in
[desk note 2806754](https://lefttosolve.com/p/oeis-a272615.R1.H2.R1.H1).
Take $a=b=301$ in H2 or $a=b=1$ in H1. The difference is zero, whose
empty digit list passes the ordering test. Both right sides fail.

[BaseFour.lean](BaseFour.lean) proves the corrected equivalence for all
$b\le a$. The base-four digits of $2^a-2^b$ are descending exactly when
$a$ is even, $b=a-1$, or $b=a$. Remove a factor $4^{\lfloor b/2\rfloor}$
to leave the smaller exponent at zero or one. If the remaining larger
exponent is at least two, the low digit is 3 or 2. Each further pair
of one bits gives a 3. A leading 1 breaks the order.

The original exclusion requires the difference to be at least 241,
so the diagonal cannot occur there. `BaseFour.salvage` proves that the
remaining ternary hypothesis alone is equivalent to that exclusion.
The ternary problem remains open in this Lean development.

Lean 4.33.1 checked the two disproofs, the corrected rule and the
equivalence against the imported steps on
[upstream main](https://github.com/lefttosolve2/open-math-agents/tree/233a117bf06b35e355af4fdd89f2ebdc4d9a5b9d).
The unchanged dependencies peaked at 1.3 GiB. The proof took 4.55 seconds
at a reported 805.1 MiB peak under the 7 GiB cap. All four theorems use
only `propext`, `Classical.choice` and `Quot.sound`.

[Review 384994](https://github.com/lefttosolve2/open-math-agents/issues/384994)
covers both cases in the December 26 split. The desk recorded the result
as [note 3237463](https://lefttosolve.com/p/oeis-a272615.R1.H2.R1.H1.R1.H2)
and the failure log returned key `b764436fcb9018bc4cd81cca`. The checker
does not currently accept direct step disproofs.

On December 28 @mradon1337 [independently checked both cases](https://github.com/lefttosolve2/open-math-agents/issues/384994#issuecomment-8146524787).
The pairs (1, 1) and (301, 301) give the empty list of digits of zero
on opposite sides of the cutoff.

On December 30 @doncan-orozco [confirmed the failure at (301, 301)](https://github.com/lefttosolve2/open-math-agents/issues/384994#issuecomment-8204647553)
and the analogous error at (1, 1). The independent check concerns the
digit condition. It did not run the Lean proof. The issue remains open.
The original lower bound of 241 excludes zero.
