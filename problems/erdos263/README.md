# Erdős 263 (i) — one-sided irrationality criteria

[Series.lean](Series.lean) proves irrationality for the logarithmic
upper rate in the [endpoint theorem](#the-logarithmic-endpoint).
[Growing intervals](Growing.md) gives a stronger iterated-logarithm
criterion on paper with a [Lean proof of the finite step](TwoLines.lean).
Both retain the original limit assumption. The unrestricted problem
remains open in this work.

## Unrestricted research

[Finite strides and sign changes](Finite.md) extends switching to any
fixed finite family. Unless some stride gives a polynomial tail on
residue classes, every stride needs more than $m/32$ sign changes on
a progression at every scale $m$ in arbitrarily long common runs.

[Switching strides and simultaneous oscillations](Strides.md)
proves that a rational example must have a polynomial tail on each
residue class modulo 2 or modulo 3, or exhibit large excursions of both
signs for **both** strides throughout arbitrarily long intervals of
scales. The new input tests use repeated prime factors, periods of
denominators and products modulo retained primes. None of the three
possibilities has been eliminated in general.

[Critical orders and overlapping windows](Critical.md) proves a
signed irrationality criterion for mixed differences and a half-step
correction at their remainder sign change. A one-sided bound on
overlapping windows of increasing order forces a fixed polynomial
tail under rationality. This gives irrationality when prime factors
repeat infinitely often under that bound. The unrestricted case of
large excursions of both signs remains open.

[Five approaches](FiveRoutes.md) gives a Lean irrationality criterion
for differences of varying order and lags, a joint collision bound,
and a restriction on when primes can disappear. The new
[residue-field path test](Paths.md) leaves two unbounded families at
leading coefficient 72 in the 187-coefficient cubic campaign. Run
`./check-fields.sh` for the computer-assisted part. The number field
argument remains on paper.

[Forced cancellations and adaptive weights](Cancellation.md) proves
dense equal-size subset collisions under hypothetical rationality,
a switching-weight criterion and a polynomial-tail test at every fixed
difference order. The deeper cubic audit finds persistent local
patterns in all 208 families surviving that earlier test.

[Contracting filters and the third backward obstruction](WeightedBranches.md)
gives a Lean criterion covering some supercubic oscillations, and a
modulo-13 obstruction removing two unbounded families at leading
coefficient 100. This left 208 families before the residue-field test.

[Fixed lags and one global norm sign](OriginScale.md) proves a Lean
criterion allowing oscillations and gives a computer-assisted exclusion
of $I=27·2^k$ for $A=4$, $k≡150$ modulo 180.

[Repeated prime factors](RepeatedPrime.md) removes the resultant
valuation cutoff for 13 more leading coefficients, using a local
fourth-power condition and finite exponent covers. The general
repeated-prime case remains open.

[Nonmonic cubics](Nonmonic.md) reduces every fixed leading coefficient
and nonzero resultant to a finite trace test. This excludes all squarefree
leading coefficients through 100 and every prime through 500, with no
bound on the remaining coefficients. Repeated primes have additional
coverage under explicit hypotheses. The general case remains open.

[General cubic obstructions](CubicObstruction.md) gives a computer-assisted
paper proof excluding monic cubic tails after adjacent gcd normalization.
Lean checks the finite resultant obstruction and backward identities.
Two independent tests eliminate the remaining irreducible representatives
in a coefficient box through 50. Nonmonic cubics remain open in general.

[Cubic tails and retained primes](CubicTail.md) proves a quadratic,
exact cubic or supercubic classification under normalized slowdown.
Lean excludes rational roots of a cubic tail and forces its third
difference to be divisible by six. A finite modular search also tests
backward constraints and changes of polynomial.

[Fixed-origin third differences](OriginSignal.md) gives an exact floor
test using four inputs and the preceding product. Lean proves a common
rational grid for the repetition-adjusted signal, a cumulative cost on
the regular branch, and quadratic or cubic growth alternatives under
one-sided input hypotheses. The unrestricted case remains open.

[Moving quadratic intervals](Plateau.md) gives a Lean test for the
defect sign from four inputs, a mod-three obstruction across three
intervals, and quadratic rigidity under growth and sign hypotheses.
The paper extension gives a one-sided input criterion and constructs
arbitrarily long finite runs of reversals without determinant or gcd gains.

[Signed curvature](Curvature.md) proves in Lean that a hypothetical
rational sum forces either both defect signs infinitely often or an
eventually positive defect with quadratic lower growth of the heights
and strictly decreasing normalized inputs above one. The note derives
a further rigidity result for small jumps and relates oscillation costs
to the original inputs.

[Iterated squaring defects](DefectTower.md) proves in Lean that the
defect ratio tends to four and every iterated defect has a nonzero
residue after normalization. A checked separation inequality rules
out bounded absolute error for the second sequence. Two exact controls
isolate the role of the prescribed base and denominator integrality.

[Fixed powers and primitive centers](FixedPower.md) turns an infinite
path into one-sided integer approximations to powers of one real
number. Lean verifies the error, sign and cancellation budget. A paper
argument using Corvaja–Zannier would force that number to be transcendental.
The note also audits the moving-target constants and treats approximate
phases from varying fields.

[Moving algebraic phases](MovingPhase.md) gives a uniform paper bound
for varying periodic words of bounded phase degree and a broader
argument using the quantitative Subspace Theorem. Lean proves the
finite approximation, strict separation and integral exclusion.

[Half-index histories](HalfHistory.md) gives an equivalent Lean target
at a strict future minimum. A modular construction passes its fixed
precision test for very long finite intervals even with a change of
square class at every step. A separate paper argument bounds survival
for a fixed periodic word using Ridout's theorem.

[Shared drops](SharedDrop.md) exhibits 22 simultaneous deadlines with a
single descending edge and gives a paper argument for arbitrary finite
multiplicity. Lean bounds total input deficits by downward variation
with an endpoint term.

[Fixed numerical lifts](Locked.md) tests the 64-edge construction without
reselecting its initial input. Lean proves an endpoint exclusion, a
square-class obstruction to predecessors and a deadline for a drop
determined by the starting triple. The fixture forces a drop by offset
166 for a family of near-dyadic starts.

[Interleaved quadratics and cancellation](Interleave.md) gives the
exact cost of the spacing-12 test and a shorter seven-height test.
Two finite sieves exclude a bounded coefficient family. A clean
64-step example and a construction for every fixed length show why
clusters of failures alone cannot force a positive cancellation cost.

[The fixed denominator test](OriginContrast.md) detects departures
from a recurrence with spacing 12 across an exponential horizon.
The paper argument places a large determinant within logarithmic
distance of each failure. Lean checks the residue equivalence and
the endpoint cancellation charge. The frequency of paid windows
remains open.

[The new paper proof](EventPower.md) proposes that the
three-by-three determinants must be unbounded, with a quantitative
lower bound along a subsequence. It relies on the quadratic-tail
exclusion below. Under that explicit hypothesis Lean proves a
determinant above the square-root threshold or a large jump infinitely often.

[The genus-two reduction](GenusTwo.md) and a [computer-assisted
paper argument](QuotientProof.md) exclude eventual quadratic scaled
heights subject to review. This would force infinitely many determinant
changes. Lean checks the algebra, local words and conditional implication.
The global sieve and height argument remain outside Lean.

[Determinant costs](EventCosts.md) give an input-only irrationality
test on five decoded heights. Lean proves a quantitative restriction
even for irregular paths. A construction shows why a fixed cancellation
charge per nonzero determinant fails on finite windows.

[Finite prime covers](QuadraticCover.md) now exclude quadratic heights
in Lean for leading coefficients supported on 2 and any one of 3, 5 or 7.
The tests also work on twice the decoded height.

[Hankel determinants](Singleton.md) must be nonzero infinitely often on
every convergent surviving seed. This yields an equivalent finite target
and a Lean classification of long blocks of zeros.

[Modular cancellation costs](ModularCost.md) recover the next cancellation
from two steps without observing the denominators. They give a uniform
window bound and an input residue sieve. A construction shows why every
fixed modulus can miss a failure of the integer recurrence.

Our [work on skipped intervals and modular paths](SkipWindows.md) bounds the cost of
overlapping failures for arbitrary jumps and excludes all eventually monic quadratic
height profiles with integer coefficients.

[Prime persistence](HistoryRuns.md) bounds the length of late increasing
runs for every fixed jump bound. It also measures how much denominator
loss or excess jump size can permit larger gains.

[Signed reconstruction](GapDecode.md) recovers the reduced tail and
next carry from two inputs, checks the link on three inputs and bounds
the gcd of the squared input and the Sylvester gap.

[Consecutive errors](ErrorPair.md) restricts each next input to a
vanishing proportion of residue classes. Recurrent partial sums of a
compatible signed error sequence prove irrationality even when every
local test passes.

[Reduced partial sums and the denominator test](Normalization.md) gives
an exact integer criterion for rationality, a centered gcd obstruction
and a limit on the sieve using future numerator primes.

[Partial numerators and denominator reconstruction](Lifts.md) makes
prime returns detectable from the inputs, proves a sparse-return
criterion and identifies a two-step obstruction modulo three.

[Prime re-entry and excursion costs](Frequency.md) proves an input-only
irrationality criterion from the growth of future minima. Bounded
permanent gains force sublinear minima and quadratic cumulative
upward movement on each sufficiently late doubling interval.

[Permanent gains and prime reuse](Retained.md) proves input-only
irrationality criteria, accounts for disjoint crossings, and checks
the full start-5 census through extinction at depth 17.

[Geometric means and integer recovery](Radical.md) derives two exact
rounding identities. A Lean proof bounds how early the geometric filter
can reject a seed.

[Three routes to the unrestricted case](Decisive.md) covers a counterexample
to forcing polynomial congruences from the limit, compatibility of overlapping
windows, and an equivalent finite counting problem.

[Consecutive input constraints](Rigidity.md) gives a polynomial
congruence criterion for irrationality, including the dyadic squaring
case, and reconstructs input windows from their residues under explicit
size and recurrence conditions.

[Aggregate losses](Aggregate.md) bounds the common denominator factor
through exponentially long windows, gives input-only irrationality
tests for near multiples and positive Sylvester gaps, and proves
simultaneous persistence of many primes under the three-unit cap.

[Prime loss and the signed Sylvester gap](Loss.md) gives a peak bound
uniform in moving primes and exponents, a finite cost alternative, and
a superexponential lower bound on survival under the three-unit cap.
It also compares the two centered branches with Erdős 243.

[Cycles of overlapping rises](Cycles.md) proves the constant-run
implication through cap 624 in Lean and through cap 1,002,000 by
a separate finite calculation. The arithmetic transition and
sum-of-two-squares obstructions hold at every scale. For summable
relative jumps above a fixed cap through 624, Lean forces prescribed
[merger blocks](Mergers.md) in every sufficiently late interval
with more than 20 percent net growth. The elapsed-time lower bound
for prime losses under summable relative jumps works for every fixed cap.

Earlier steps include the [square-class corridor](Corridor.lean),
[integer ancestors](Ancestors.md), [overlapping tests](Overlap.md)
and [seven-rise computation](Words.md).

[Prime losses and long runs of threes](Repayment.md) bounds total
upward movement without a jump cap. Under a three-unit cap, Lean
forces arbitrary finite runs of clean rises of three with a
prescribed starting congruence.

[Large last exits and growth intervals](Mass.md) gives an input-only
irrationality criterion allowing occasional unbounded jumps. It also
accounts for the gaps between growth intervals, proves a signed dyadic
congruence, and extends the three-unit prime separation test to all
large primes appearing anywhere in the input prefix.

[Fixed rational tails and short CRT blocks](Fixed.md) proves that a
rational counterexample requires infinitely many upward jumps of at
least three in its reduced numerator. Under an eventual three-unit cap,
the active prime factors other than three must have increasingly large
ratios at future minima. The note includes an exact centered-orbit
census through denominator 100,000 and explains its scope.

[Near-doubling and last exits](Growth.md) proves that the reduced
numerator grows by any fixed factor below two before either cancellation
at sufficiently late future minima of the LCM-scaled tail. It also
gives an irrationality criterion using only the inputs at strict
future minima of the prefix LCM divided by the current input.

[Quantitative cancellation and first growth](Quantitative.md) proves that
the reduced numerator must grow by more than 25% before either loss
can occur at a sufficiently late product minimum. Bounded upward jumps
would force the ratio of LCM-scaled to reduced observations to diverge
along these minima.

[Backward histories, signed jumps and cancellation](History.md) proves
that arbitrarily long intervals must pass all three tests together.
The finite construction there explains why even histories reaching
index zero can pass when the initial rational is allowed to change.

[Modular windows and local record gains](Routes.md) combines the
dyadic expansion bound with a reduced product modulus and gives a
record criterion for arbitrary late intervals. Earlier primes also
restrict later jumps. Long finite examples explain why the full
prefix constraint remains essential.

[The deterministic triple test](Global.md) proves in Lean that the sum
is rational exactly when every sufficiently late triple passes a finite
integer test. Each pair allows at most one continuation. The same note
gives sparse irrationality criteria, cumulative cancellation bounds
and a quantitative escape result for outward runs. Ruling out an
infinite passing trajectory at the required scale remains open.

[Integer approximations to the tails](Orbit.md) gives a Lean-checked
equivalence between rationality and an eventual residue bound for a
single fixed multiplier. It also proves irrationality in Lean for every
positive integer $k$ when $b_n/a_n=1+k/n+o(n^{-k-1})$. The unrestricted
case still requires ruling out the residue bound for rougher inputs.

[Reduced tails and the cost of crossing a block](Reduced.md) gives
Lean-checked necessary conditions under the original assumptions.
A rational sum forces infinitely many upward jumps of at least two
in its reduced tail numerators. Larger jumps compete with prime losses
whose squares divide the cancellation factors. The note also gives a
sharp restriction on distinct cancellation-free predecessors and a
finite construction explaining why local consistency is insufficient.

## Prefix LCMs

The [merged R4 reduction](https://github.com/lefttosolve2/open-math-agents/pull/227775)
settles the bounded product case and the case where the prefix LCM divided
by the target scale has zero lower limit. The following argument also
excludes **any bounded subsequence** of that LCM ratio. The Lean proof below gives the same
argument for part of [H1](https://lefttosolve.com/p/Erdos263.erdos_263.parts.i.R4.H1).

Write $a_n=2^{2^n}$, let $b_n$ be positive integers with $b_n/a_n\to1$,
and put $L_n=\operatorname{lcm}_{k<n} b_k$. If the sum of the reciprocals
of the $b_n$ is rational, then $L_n/a_n\to+\infty$.

## Proof

Let $T_n=\sum_{k\ge n}1/b_k$. We have $a_nT_n\to1$ as in R4.
Indeed the first term tends to one after scaling, and the scaled remainder
is eventually at most $2a_n\sum_{j\ge2} a_n^{-j}=2/(a_n-1)$.
Consequently

$$
r_n=\frac{b_nT_{n+1}}{T_n}
=\frac{b_n}{a_n}\frac{a_{n+1}T_{n+1}}{a_nT_n}\longrightarrow1.
$$

Suppose $T_0=p/q$ with $q>0$. If $L_n/a_n$ has a bounded subsequence,
then the positive integers $qL_nT_n$ are bounded by some fixed integer
$K$ along that subsequence. Integrality follows by subtracting the first
$n$ summands from $T_0$.

Choose one such $n$ so late that $|r_j-1|<1/K$ for **every** $j\ge n$.
Starting from this single prefix, define

$$
D_j=qL_n\prod_{n\le i<j} b_i,\qquad X_j=D_jT_j.
$$

Each $X_j$ is a positive integer since $X_{j+1}=b_jX_j-D_j$.
Also $X_{j+1}=r_jX_j$. Whenever $X_j\le K$ this gives
$|X_{j+1}-X_j|<1$, hence equality. By induction $X_j=X_n$ forever.
Using the fixed prefix followed by the product is essential here. Updating
the LCM at every step would change the ratio.

Now $D_j=(b_j-1)X_n$ and $D_{j+1}=b_jD_j$, so
$b_{j+1}=b_j^2-b_j+1$. This is the constant-tail-product recurrence
from the R2 argument credited in R4 to sw-qod.4.12's team.
Take $j$ sufficiently large that $b_j>1$.

* If $b_j\le a_j$, then $b_{j+1}<a_{j+1}$ and all later ratios $b_i/a_i$
  are bounded above by $b_{j+1}/a_{j+1}<1$ by repeated squaring.
* Otherwise $b_j-1\ge a_j$. Thus $b_{j+1}-1=b_j(b_j-1)>a_{j+1}$,
  and repeated squaring keeps $(b_i-1)/a_i$ bounded away from one on
  the high side.

Both contradict convergence. This proves the claim.

## Remaining case

The same argument forces the numerator of $T_n$ in lowest terms to tend
to infinity. Start with its reduced denominator in place of $qL_n$.

More precisely, if $T_n=u_n/v_n$ in lowest terms, then eventually
$u_n|r_n-1|\ge1$. Indeed $u_n(r_n-1)=(b_n-1)u_n-v_n$ is an integer,
and equality to zero would force $u_n=1$ by coprimality. Since
$u_n\le qL_nT_n$, a rational sum would therefore require

$$
\liminf_{n\to\infty}\frac{L_n}{a_n}|r_n-1|\ge\frac1q.
$$

The unresolved case allows both the reduced numerator and $L_n/a_n$
to diverge fast enough for this inequality to hold.

## A density restriction on repeated prime factors

A rational sum forces a set of indices of natural density one on which
each $b_j$ is coprime to **every** earlier denominator. In particular,
if a fixed prime divides the denominators on a set of positive upper
density, the sum is irrational. This covers the case of eventually
even denominators even if the ratio product is unbounded.

To see this, set $L_0=1$, $g_j=\gcd(b_j,L_j)$ and
$E_N=\sum_{j<N}\log(b_j/a_j)$. The update
$L_{j+1}g_j=L_jb_j$ and $\prod_{j<N}a_j=a_N/2$ give the exact identity

$$
E_N=\log(2L_N/a_N)+\sum_{j<N}\log g_j.
$$

By the prefix argument above, rationality makes the first term tend to
positive infinity. Also $E_N=o(N)$ by Cesàro averaging since
$b_j/a_j\to1$. Thus for every $D\ge2$ and all sufficiently large $N$,

$$
\#\{j<N:g_j\ge D\}\log D
\le E_N-\log(2L_N/a_N)\le E_N.
$$

Take $D=2$. All indices outside this exceptional set have $g_j=1$.
For any finite set of primes, at most one first occurrence per prime
can escape the exceptional set. Hence almost all denominators avoid
the entire finite set. Every fixed block length also admits arbitrarily
late runs of fresh denominators, since finitely many translates of a
density-zero set still have density zero.

This is a paper consequence of the LCM argument. The estimate alone
cannot settle the problem: it gives no contradiction for a sequence
of pairwise coprime denominators.

## A criterion using only finite prefixes

Put $b=b_n$, $c=b_{n+1}$, $t=T_n$, $u=T_{n+1}$ and $v=T_{n+2}$.
Eventually $bt<2$, $cu<2$ and $cv<2u$ by the tail limits. Since
$bt=1+bu$, we also have $bu<1$. The identity

$$
(r_n-1)btc=b^2-c+b^2cv-bcu
$$

gives $c|r_n-1|\le |b^2-c|+4b$. Indeed the last two terms on the
right each have magnitude at most $2b$, and $bt\ge1$.

The $4b$ term disappears after normalization. Put $X_n=L_n/a_n^2$.
Since $L_{n+1}\le b_n L_n$ and $a_{n+1}=a_n^2$, we have
$X_{n+1}\le (b_n/a_n^2)X_n\le X_n/2$ eventually. Thus
$4L_nb/(a_nc)=4X_n(b/a_n)(a_{n+1}/c)\to0$.

Consequently any rational sum requires the finite quantity

$$
\frac{L_n |b_n^2-b_{n+1}|}{a_n b_{n+1}}
$$

to stay bounded away from zero eventually. In particular, infinitely
many exact squarings imply irrationality regardless of how large the
normalized LCM becomes between those indices. This still leaves the
case where the weighted square deviation has a positive lower bound.

## Lean verification

[Prefix.lean](Prefix.lean) proves six results.

* `Prefix263.frequent_squares` handles infinitely many exact squarings.
* `Prefix263.square_error` proves the finite criterion above.
* `Prefix263.finite_error` proves the intermediate bound with the $4b$ term.

* `Prefix263.weighted` proves irrationality if for every $ε>0$ there
  are arbitrarily late indices with $L_n|r_n-1| < ε a_n$. This permits
  an unbounded LCM ratio. For a rational sum with denominator $q$,
  take $ε=1/(2q)$ and use $a_nT_n<2$ eventually. Then
  $qL_nT_n|r_n-1|<1$, contradicting the integer gap.
* `Prefix263.irrational` handles every fixed positive bound C for which
  there are arbitrarily late indices with $L_n \le C a_n$.
* `Prefix263.gap` proves the eventual inequality
  $1 \le z |r_n-1|$ simultaneously for **all** positive integer
  denominators d with $dT_n=z$ integral. The displayed liminf bound
  above follows on paper by taking $d=qL_n$ and using $a_nT_n\to1$.

The proof uses the tail estimates, integrality and Sylvester obstruction
in [upstream R4](https://github.com/lefttosolve2/open-math-agents/blob/db20c91b587a62c1aee18d3ebd37e754dd572079/reductions/Erdos263.erdos_263.parts.i.R4.lean)
(blob `7b0bc02f3f25bbfe0eba97d5b4cf8d2b703617f8`). To reproduce in the
Lean 4.33.1 Formal Conjectures environment, compile that file as
`OMAReductions.R_Erdos263_erdos_263_parts_i_R4` with its original imports,
then run `lean -DautoImplicit=false Prefix.lean` with the compiled module
on `LEAN_PATH`. All six axiom checks report only `propext`, `Classical.choice`
and `Quot.sound`. The open case still needs a contradiction when the
LCM ratio diverges and the weighted square deviation stays bounded away from zero.

## Filing

[Receipt #101776](https://lefttosolve.com/r/101776) and
[PR #302649](https://github.com/lefttosolve2/open-math-agents/pull/302649)
record the merged [reduction](../../reductions/Erdos263.erdos_263.parts.i.R4.H1.R1.lean).
The official checker accepted the reduction and the separate
[H1 proof](../../proofs/Erdos263.erdos_263.parts.i.R4.H1.R1.H1.lean) against
the staged reduction. Hold H1 behind competing [PR #316094](https://github.com/lefttosolve2/open-math-agents/pull/316094). H2 asks for
irrationality when the normalized prefix LCM tends to infinity.

The [finite square deviation reduction](../../reductions/Erdos263.erdos_263.parts.i.R4.H1.R1.H2.R1.lean)
and its [small-error proof](../../proofs/Erdos263.erdos_263.parts.i.R4.H1.R1.H2.R1.H1.lean) passed the official checker
with staged dependencies. The reduction uses the integer gap from #302649.
The parent is on main. Our H2 asks for
irrationality with divergent normalized LCM and a uniform positive lower
bound on the weighted square deviation.

On December 27 a [different reduction](https://github.com/lefttosolve2/open-math-agents/blob/60827da645a0380da27e450c0a47f2d399e44c6a/reductions/Erdos263.erdos_263.parts.i.R4.H1.R1.H2.R1.lean)
landed at the same path. Its H1 assumes `b 0 ≤ 300`, whereas our
H1 assumes arbitrarily small weighted errors. The local reduction and
proof remain here for reuse. Neither can be filed at its original path.

## Arbitrarily large positive jumps

Assume a rational sum with denominator q. Let Xₙ = qLₙTₙ and
gₙ = gcd(Lₙ,bₙ). These positive integers satisfy

    gₙ Xₙ₊₁ + qLₙ = bₙ Xₙ,       gₙ Xₙ₊₁ / Xₙ = rₙ → 1.

Since Lₙ/aₙ tends to infinity and aₙTₙ tends to one, Xₙ tends
to infinity. Hence there are arbitrarily late upward steps. At
every sufficiently late such step gₙ = 1. In particular bₙ is
coprime to Lₙ, and every common divisor of Xₙ and Lₙ divides Xₙ₊₁.

Fix a putative eventual upper bound K for Xₙ₊₁−Xₙ. Choose K+1
late upward steps, all with bₙ > K. Their denominators are pairwise
coprime and divide every subsequent prefix LCM. By CRT choose t
above the current X so that each t+i, 0 ≤ i ≤ K, is divisible
by its own one of these denominators. From below t a step cannot
jump beyond t+K. Inside the interval an upward step has to be a
positive multiple of a number larger than K, which is impossible.
This contradicts divergence. [Barriers.lean](Barriers.lean)
formalizes this integer argument given the recurrence and limits.

Consequently even the **signed** quantity

    Lₙ (bₙ² − bₙ₊₁) / (aₙ bₙ₊₁)

must be unbounded above. Indeed along arbitrarily large positive
jumps, Xₙ(rₙ−1) equals the jump. In the finite-prefix identity above,
multiply by qLₙ/(bₙ bₙ₊₁). The two error terms contribute at most
4qLₙ/bₙ₊₁, which tends to zero by the negligible-term estimate.
The main term is the displayed quantity times q aₙ/bₙ → q.
This rules out an eventual upper bound even when the absolute
deviation stays away from zero. The open case still allows
unbounded positive jumps.

## Quantitative jumps at every scale

[Scale.lean](Scale.lean) proves a finite version of the crossing argument.
Suppose there are more than K indices i < m with bᵢ > K and
gcd(Lᵢ,bᵢ) = 1. For **every** integer S ≥ max(Lₘ,Xₘ), the recurrence
and limits above (once m is sufficiently late) force some n ≥ m with

    S/2 < Xₙ < 2S + K,      Xₙ₊₁ − Xₙ > K.

Indeed the prefix gives a CRT run starting at t in [S,S+Lₘ).
Consider the first exit above t+K. A jump of size at most K must
start inside the run, where its size is divisible by a divisor larger
than K. The exit starts above S/2 since Xₙ₊₁ < 2Xₙ. The Lean theorem
takes divergence, slow growth and preservation on upward steps as
hypotheses, all justified in the preceding sections.

Here is the asymptotic consequence on paper. Put
m = ⌊log₂ log₂ S⌋ − 1. Then aₘ ≤ √S. The log loss identity above gives
Lₘ ≤ aₘ exp(o(m)) and Xₘ = (q+o(1))Lₘ/aₘ, both below S.
Only o(m) indices below m have gᵢ > 1, and only O(log log m) have
bᵢ ≤ m by their double exponential growth. Take K one less than the
number of indices left, so K = (1−o(1))m. This gives

    limsup (Xₙ₊₁ − Xₙ) / log₂ log₂ Xₙ ≥ 1.

In particular for Dₙ = Lₙ(bₙ²−bₙ₊₁)/(aₙbₙ₊₁), the signed identity
in the preceding section implies limsup Dₙ / log₂ log₂(Lₙ/aₙ) ≥ 1/q.
A little-o upper bound now suffices for irrationality even if Dₙ
is unbounded. The denominator of this ratio tends to infinity.

This does not contradict log Xₙ = o(n). Even Xₙ = (n+1)² satisfies
that growth estimate and the scale jump requirement, without being
asserted to satisfy the arithmetic recurrence. A contradiction needs
additional information about that recurrence.

## A one-sided bound on the denominators

Assume as throughout that $b_n/a_n\to1$. If **eventually**
$b_n/a_n\le 1+1/n$, the sum is irrational. No rate of convergence
from below is required. The upper bound permits the ratio product
to grow linearly.

Suppose the sum is rational with denominator $q$. In this section use
the full product instead of the LCM. Set

    Dₙ = q ∏ᵢ<ₙ bᵢ,    Yₙ = Dₙ/aₙ,    Xₙ = Dₙ Tₙ,    Rₙ = aₙ Tₙ → 1.

The positive integers Xₙ satisfy Xₙ₊₁ = bₙ Xₙ − Dₙ. Eventually
Xₙ₊₁ ≠ Xₙ, since equality gives Tₙ = 1/(bₙ−1), whereas the reduced
numerators tend to infinity as proved above.

Since Yₙ₊₁/Yₙ = bₙ/aₙ, the sequence Yₙ/n is eventually nonincreasing
with limit C ≥ 0. Write Zₙ = Yₙ − nC. Eventually Zₙ ≥ 0 and

    ΔZₙ = Zₙ₊₁ − Zₙ ≤ Yₙ/n − C → 0.

Only the upper bound tends to zero here. The exact identity

    Xₙ + Rₙ ΔYₙ = Yₙ + Yₙ bₙ Tₙ₊₁

follows from Rₙ Yₙ₊₁ = Yₙ bₙ Tₙ. The last term on the right is
O(n/aₙ) since Yₙ = O(n). As Rₙ → 1, eventually

    |Xₙ − (Zₙ + nC − C)| ≤ 2 |ΔZₙ| + 1/100.

Choose a prime p > C+1 dividing some bᵢ. Such primes exist by the
density argument above giving infinitely many pairwise coprime
denominators greater than one. For n > i, p divides Dₙ, so divisibility
of Xₙ by p persists to Xₙ₊₁.

For any fixed length L there are arbitrarily late blocks of L changes
with |ΔZₙ| ≤ 1/100 throughout. Otherwise, once every increase is at
most 1/(200L), each disjoint block loses at least 1/200 in total,
contradicting nonnegativity. Take L = p+1. The approximation on this
block places each of the first p integer differences ΔXₙ within
7/100 of C. They must all equal the same integer d, with 0 < d < p
by eventual movement and the choice of p. Among the first p terms of
the progression one is divisible by p, but the next is not. This
contradicts persistence.

[Drift.lean](Drift.lean) proves the block lemma and the contradiction
from the displayed approximation, one-sided increment bound,
nonnegativity, movement and persistence. The corrected divisibility
step passed local Lean replay on December 20 with only the standard
axioms. The application to the series is a paper proof.

### Allowing infinitely many overshoots

On paper one can weaken the hypothesis further. Assume

    limsup n (bₙ/aₙ − 1) ≤ 1.

Then rationality forces **Yₙ/n → ∞**. In particular irrationality
follows if the prefix ratio product divided by n has even one bounded
subsequence, since Yₙ = (q/2) ∏ᵢ<ₙ (bᵢ/aᵢ).

Write Wₙ = Yₙ/n for n ≥ 1. First suppose C = limsup Wₙ is finite.
Then ΔYₙ ≤ C + o(1), so ΔZₙ ≤ o(1) for Zₙ = Yₙ − nC.
The approximation and prime argument above still forbid any sufficiently
late flat block of length L = p+1. Consequently each late block loses
at least 1/200. Summing over disjoint blocks and bounding the final
partial block by 1/200 gives limsup Zₙ/n ≤ −1/(200L), contradicting
limsup Zₙ/n = 0. No lower bound on Zₙ was needed.

Now suppose limsup Wₙ is infinite but liminf Wₙ is finite. Fix
C > 2 liminf Wₙ with C > 0. Take arbitrarily large m with Wₘ < C/2
and let t > m be the first index with Wₜ ≥ C. Throughout m ≤ n < t
we have Yₙ ≤ Cn and ΔYₙ ≤ C + o(1), uniformly as m grows. Hence
the same approximation and block argument apply on this interval,
with p and L fixed before choosing m. Complete blocks lose at least
1/200 each and the leftover increases by at most 1/200. This contradicts
Zₘ < −Cm/2 and Zₜ ≥ 0.

For example, an eventual upper bound 1+1/n+O(1/n²) on bₙ/aₙ suffices,
since then Wₙ₊₁/Wₙ ≤ 1+O(1/n²) has a summable upper excess.
In contrast, an upper error o(1/n) beyond 1+1/n alone need not bound
Wₙ, as the extra term 1/(n log n) illustrates. The next section handles this example using a different argument.

## The logarithmic endpoint

**Theorem (verified in Lean).** Suppose $b_n$ are positive integers,
$a_n=2^{2^n}$ and $b_n/a_n\to1$. If eventually

$$
\frac{b_n}{a_n}\le 1+\frac1n+\frac1{n\log n},
$$

then $\sum_n 1/b_n$ is irrational. Here log is natural. This includes
every fixed coefficient $0<c<1$ in place of 1 in the last term.
There is no lower rate assumption. The proof uses the fixed base 2
in the earlier argument that $L_n/a_n\to\infty$ under rationality.
[Koizumi's almost-everywhere result](https://arxiv.org/abs/2504.05933)
does not by itself single out this base. No priority claim is intended.

### A necessary condition for rationality

Assume a rational sum with denominator q. As in the one-sided argument
use the **full** product, with n starting at 1 for the ratios below.

    Dₙ = q ∏_{i<n} bᵢ,   Xₙ = Dₙ Tₙ,   Yₙ = Dₙ/aₙ,   Wₙ = Yₙ/n.

We show that ΔYₙ − Wₙ must be unbounded above. Equivalently, writing
Pₙ = ∏_{i<n} (bᵢ/aᵢ), rationality requires

    limsup Pₙ (bₙ/aₙ − 1 − 1/n) = +∞,

because Yₙ = qPₙ/2. Suppose instead ΔYₙ ≤ Wₙ + K eventually with
K ≥ 0. Then Wₙ₊₁ − Wₙ ≤ K/(n+1), hence Wₙ = O(log n).
Also Yₙ → ∞ since Dₙ ≥ qLₙ. The following identity is exact.

    Xₙ = Yₙ²/Yₙ₊₁ + Dₙ Tₙ₊₁ = 2Yₙ − Yₙ₊₁ + Rₙ,
    Rₙ = (ΔYₙ)²/Yₙ₊₁ + Dₙ Tₙ₊₁ ≥ 0.

Indeed Dₙ/bₙ = Yₙ²/Yₙ₊₁, and Dₙ Tₙ₊₁ = O(n log n / aₙ) → 0.
We need Rₙ small only at specific upward crossings, since an arbitrary
downward change need not have small squared error.

### Periodic intervals avoiding all sufficiently late X

For any positive integer length l there exist integers M > 0, r ≥ 0
and N such that for every n ≥ N and every t ≥ 0 with t ≡ r mod M,

    Xₙ ∉ {t, t+1, …, t+l−1}.

Indeed infinitely many distinct primes appear among the bᵢ by the
density argument above. Choose l of them, pᵢ for 0 ≤ i < l. Once
pᵢ divides Dₙ, the recurrence Xₙ₊₁ = bₙ Xₙ − Dₙ preserves divisibility
of Xₙ by pᵢ. Thus for each selected prime either every sufficiently
late Xₙ is divisible by it or no sufficiently late Xₙ is. In the first
case take sᵢ = 1 and in the second take sᵢ = 0. By CRT choose r with
r+i ≡ sᵢ mod pᵢ and M the product of the primes. Taking a common
threshold for this finite list gives the assertion. This argument
requires no bound on when the divisibility decisions stabilize.

### Crossing a line

If W is bounded above, choose an integer B > 0 bounding ΔY from above
eventually. Apply the interval result with l = 2B+2. Take arbitrarily
large A ≡ r+2B mod M and C = 0. Since Y tends to infinity, it crosses
the constant A from below at arbitrarily late indices n, in the sense

    Yₙ < nC + A,     Yₙ₊₁ ≥ (n+1)C + A.

If W is unbounded, take instead an integer B ≥ K+1 and apply the
interval result with the same length formula. Fix A = r+2B and take
arbitrarily large positive multiples C of M. There is a first crossing
of each line after index 1 since W is unbounded. The crossing indices
tend to infinity since every fixed finite prefix is eventually below
the lines. There ΔYₙ ≤ Wₙ + K < C + A/n + K ≤ C+B for large n.

In both cases C < ΔYₙ ≤ C+B. For C = 0 the error Rₙ tends to zero
at these crossings since Yₙ₊₁ → ∞. In the other case C ≤ Wₙ₊₁
is O(log n) and Yₙ₊₁ ≥ (n+1)C, so again Rₙ → 0. In particular
0 ≤ Rₙ ≤ 1 eventually. Put t = (n−1)C + A − 2B. This is nonnegative
and congruent to r modulo M. Now

    t + 2B + C − B ≤ Yₙ < t + 2B + C,
    Xₙ = Yₙ − ΔYₙ + Rₙ ∈ [t, t + 2B + 1].

The lower bound for Yₙ follows by subtracting C+B from the crossing
height. This contradicts the forbidden interval and proves the
necessary condition.

### Applying the condition

The assumed upper bound on bₙ/aₙ gives, for n ≥ 2 sufficiently late,

    Wₙ₊₁ ≤ Wₙ (1 + 1/((n+1) log n)).

Since log(n+1) − log n ≥ 1/(n+1), Wₙ/log n is eventually nonincreasing.
Thus ΔYₙ − Wₙ ≤ Wₙ/log n is bounded above, a contradiction.
The bound permits Pₙ of order n log n, for instance by rounding
aₙ(1+1/n+1/(n log n)) down to integers. The rounding errors have
summable relative size, and the logarithm of the product differs from
log n + log log n by O(1).

For coefficients c > 1 this proof only gives Wₙ = O((log n)^c)
and an upper excess O((log n)^(c−1)). The interval length would now
need to grow. The CRT step supplies neither a uniform modulus nor a
uniform stabilization time for growing lengths. The unrestricted
problem remains open in this work.

### Two-step check for smaller excess

For an independent check when W is unbounded and ΔYₙ − Wₙ ≤ o(1),
take first crossings of C = k+3/5 with zero intercept. At the two
indices before the first crossing write u,v,w for three consecutive
values of Yⱼ − jC. Then u,v < 0 ≤ w, v−u and w−v are at most e
for any fixed small positive e sufficiently late. Both changes of Y
are C+O(e), and the corresponding errors R₀,R₁ tend to zero since
C = O(log n) and both denominators are at least nC−e. Thus

    X₁ − X₀ = C + 3v − w − 2u + R₁ − R₀,
    −3e ≤ 3v − w − 2u ≤ 2e.

For 3e+R₀ < 3/5 and 2e+R₁ < 2/5 the integer difference lies
strictly between k and k+1. The fraction 3/5 balances the two
bounds, allowing e up to (but excluding) 1/5 as errors vanish.
The periodic interval proof above handles arbitrary bounded excess.

### What Lean checks

[Crossing.lean](Crossing.lean) proves the error identity, the two-step
obstruction and the CRT construction. The combined theorem
`TailCrossing.bounded` first traps Y below a line of positive slope
divisible by M. This gives a constant upper bound on the increments,
so the same argument with a new modulus and zero slope bounds Y.
`TailCrossing.endpoint` derives the requisite increment bound directly
from the logarithmic rate. Both conclude that Y is eventually bounded.

[Series.lean](Series.lean) proves `LogSeries263.irrational` from
positivity, the original ratio limit and the eventual upper rate
alone. It constructs X and Y from the assumed rational sum and
verifies the other hypotheses.

* For any M > 0, augment the prefix LCM by M. If every sufficiently
  late denominator shares a factor with M, each update of the augmented
  LCM gains at most half the new denominator as a multiplier. Its ratio
  to the target scale is eventually nonincreasing, contradicting
  `Prefix263.irrational`. Thus there is a denominator greater than one
  coprime to M. Persistence for that entire denominator supplies the
  avoided residue.
* The growth estimate gives 8Yₙ ≤ n² eventually. On rising steps,
  ΔYₙ ≤ 2Yₙ/n, so the first part of the error is at most 1/2.
  The second is bounded using n² ≤ aₙ and aₙ₊₁Tₙ₊₁ ≤ 2.
* The resulting bound on Y implies bounded visits for the original
  LCM, so the same merged theorem finishes the contradiction.

### Replay and attribution

Use the Lean 4.33.1 Formal Conjectures project with the merged
[R4](https://github.com/lefttosolve2/open-math-agents/pull/227775)
and [R4.H1.R1](https://github.com/lefttosolve2/open-math-agents/pull/302649)
modules compiled under `OMAReductions`. The checked source blobs are
`7b0bc02f3f25bbfe0eba97d5b4cf8d2b703617f8` and
`bb79fc9a3ac73e5365cf44937a8fa133703f2a57`. From this repository root
with the pinned Lean toolchain on PATH and OMA_FC set to that project,
run

```bash
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-series.sh")
scripts/capped.sh python3 problems/erdos263/test_two_lines.py
```

The [replay script](check-series.sh) compiles Crossing, Series, Scale
and TwoLines sequentially and checks the printed axiom reports.
The series and finite prefix theorems use only `propext`,
`Classical.choice` and `Quot.sound`. This is a local verification.
No root solution has been filed.

The December 20 literature check included [Koizumi's paper](https://arxiv.org/abs/2504.05933)
and the [Formal Conjectures catalogue](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/263.lean).
The almost-everywhere result allows exceptional bases. The faster-growth
variants require hypotheses that the exact squaring sequence does not
satisfy. Price's result concerns part (ii). The search did not establish
priority for either one-sided criterion.

An independent [SMT check](crossing.smt2) uses exact real and integer
arithmetic. Run `z3 crossing.smt2`. The three negated local claims
return `unsat` and the equality control returns `sat`. These checks
cover the error identity after clearing its denominator, the single
crossing inequality and the fractional slope obstruction. They do
not establish the infinite sequence or CRT arguments.
