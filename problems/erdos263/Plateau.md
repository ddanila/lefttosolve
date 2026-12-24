# Moving quadratic intervals and a four-input test

**Erdős 263(i) remains open.** Write $A_i=2^{2^i}$, $B_i=b_i/A_i$,
$W_i=\prod_{j<i}B_j$. Assume positive integer inputs and $A_i/b_i\to1$.
Under hypothetical rationality use the single path $X$ supplied by the
[curvature dichotomy](Curvature.md). Put $x=X_i$, $y=X_{i+1}$,
$d_i=\Delta X_i$, $e_i=\Delta d_i$, $h_i=\Delta e_i$, with forward
differences. An interval of length $L$ in $e$ uses $L+2$ heights.

## A test on four inputs (Lean)

Define $Q_i=b_i^2/b_{i+1}$ and

$$ S_i=2Q_{i+1}Q_{i+2}-5Q_{i+1}^2+4Q_i Q_{i+1}-Q_i^2. $$

[InputSign](InputSign.lean) proves $|x^2 y^2 S_i-F_i|<1$ on a path
from index $\max(n,6)$, where $n$ is the start and $F_i$ the nonzero
integer curvature defect. Indeed for $j=i,i+1,i+2$ the quotient
overestimates $r_j=X_{j+1}/X_j$ by at most $4/A_i$. Substitution in
the form above costs at most $192/A_i$, less than $1/(x^2 y^2)$.
Thus the signs agree exactly.

In particular $S_i>0$ infinitely often. Either $S_i<0$ infinitely
often too, or eventually $S_i>0$ and $B_i>B_{i+1}>1$. This necessary
condition uses only inputs. All inequalities can be tested using integers.

## The positive branch (Lean)

[PlateauBound](PlateauBound.lean) formalizes and strengthens the
small-jump argument. If $S_i>0$ eventually and
$82d_i^3\le X_i^2$ eventually, then $e_i$ is eventually nondecreasing.
For a late $i$, take the last $j$ with $2X_j\le x$. The path is
increasing, $4X_j\ge x$, and $x\le2(i-j)M$ where $M$ is the largest
step between $j$ and $i$ inclusive. Summing the decreasing drops in
$r$ gives
$$(i-j)(d_i^2-e_i x)X_j\le d_jxy,\qquad x|e_i|\le16M^2.$$
Now $82M^3\le x^2$ suffices for the [integer rounding test](CurveCost.lean).
The same bound $x|e_i|\le16M^2$ controls the local quadratic coefficient
without the cubic hypothesis.

[PlateauTail](PlateauTail.lean) proves that $X_i=O(i^2)$ alone on
this branch forces an exact quadratic tail. For $X_i\le Ci^2$ use
$144X_{\lfloor i/2\rfloor}\ge i^2$ and decreasing ratios on the last
half to get $d_i\le288C^2i$. This implies the cubic hypothesis and
bounds $e_i$ above by log concavity. A bounded nondecreasing integer
sequence stabilizes.

[PlateauResult](PlateauResult.lean) proves that any such path with
eventually nondecreasing $e_i$ has an exact quadratic tail or
$X_i/i^2\to\infty$. In the unbounded case sum the lower bound
$e_i\ge16(C+1)$ twice starting at a positive jump to beat $Ci^2$
eventually for each $C$. None of these proofs assumes the
[computer-assisted general quadratic exclusion](QuotientProof.md).

## Transitions between intervals (Lean)

[Plateau](Plateau.lean) proves

$$J_i=d_i^2-e_i d_i-2e_iX_i,\qquad J_{i+1}-J_i=-h_i(X_{i+1}+X_{i+2}).$$

Thus $J$ is constant on each interval and decreases at upward
transitions. On the regular tail each increase of size $h$ consumes
at least $2hX_{i+1}$ of this invariant. In terms of the inputs,
$B_i^2>r_i$ eventually, so $d_i<x(B_i^2-1)$ and
$e_i<d_i^2/x<x(B_i^2-1)^2$. If $B_i$ decreases over a run, the same
bound with the initial $B$ and terminal height applies throughout.
In particular, on a run starting at $m$ with $e>0$, summing the
step increases gives
$Le=d_{m+L}-d_m<X_{m+L}(B_m^2-1)-d_m$. Combine this with the
prime bound below by taking the smaller bound. These inequalities
alone give no lower bound for $J$.

* For any prime $p\nmid 2e$ dividing the starting $J$, a constant-$e$
  run has length less than $p$. At some offset below $p$, $d=0$ modulo
  $p$, so $J=0$ forces two consecutive zero heights. The edge forces
  the third to vanish, contradicting $e\ne0$ modulo $p$. This also
  works for $J=0$ whenever $p\nmid 2e$. No division at a bad prime is used.
* Every run of length at least four has even $e$. For odd $e$ the
  heights modulo two alternate with their complements two steps later.
  Two consecutive zeros followed by a one violate the edge.

[PlateauJoin](PlateauJoin.lean) proves a restriction across arbitrarily
long middle intervals. All of the following residues are modulo three.
If four consecutive second differences equal $a\ne0$, the state
at the end satisfies $b_iX_i=X_{i+1}$, and $d_i=0$ implies $X_i=a$.
The kernel checks this finite implication by tracing four incoming
edges. The first equality persists forever by the edge recurrence.

If the next $L\ge2$ differences are zero, persistence forces $d_i=0$
at entry to this linear interval. Otherwise the three successive
heights run through all residues and a zero is followed by a nonzero.
Consequently the height remains $a$ there. Two subsequent equal
nonzero differences $c$ force $c=a$. In particular the pattern
$1^4,0^L,2^2$ is impossible, as is its negative.

**Counting consequence (paper).** In a sequence of adjacent strictly
increasing constant runs each of length at least four, at most two of
$6k+4,6k+6,6k+8$ can occur for each integer $k$. They are consecutive
even values, so all three would be consecutive runs. Partitioning the
even integers this way gives total increase at least $3R-O(1)$ across
$R$ such runs. Short intervening runs can invalidate this count.
The argument does not force changes to occur often.

## Oscillations and a one-sided criterion

Write $F_i=2x^2yh_i+R_i$, where

$$R_i=-6x^2d_ie_i-5x^2e_i^2+4xd_i^3+4xe_id_i^2-d_i^4.$$

[WeightedSign](WeightedSign.lean) proves that if $|R_i|<x^2y$ and
$h_i\ne0$, then $yS_i$ has the same sign as $h_i$ and strictly larger
magnitude. Integrality absorbs the error of less than one.
[PlateauResult263.weighted](PlateauResult.lean) therefore gives the
quadratic-or-faster conclusion even for oscillating signs when the
remainder bound and $yS_i\ge-1$ both hold eventually.

### Input-only consequence (paper, for review)

Suppose in addition that

$$ W_i^{1/3}|B_i-1|\to0,\qquad W_i\max(0,-S_i)\to0. $$

Then rationality forces $W_i/i^2$ to have a limit in $(0,\infty]$.
In particular **$\liminf W_i/i^2=0$ suffices for irrationality**
under these two extra hypotheses.

1. On a rational path $X_i/W_i\to c$ for some $c>0$. Indeed
   $r_i=Q_i+O(1/A_i)$ and $Q_i=B_i^2/B_{i+1}\to1$, so the product
   of $r_i/Q_i$ converges to a positive constant. The product of $Q_i$
   telescopes to a constant times $W_i/B_i$. Also $X_i\to\infty$
   by eventual proportionality to the escaping scaled orbit in
   [Curvature263.jumps](Curvature.lean).
2. Thus $r_i-1=o(x^{-1/3})$ and $d_i=o(x^{2/3})$. By the form estimate
   $c_i=F_i/(x^2 y^2)=S_i+O(1/A_i)$, so $c_i^-=o(1/x)$.
   With $\delta_i=r_{i+1}-r_i$, the curvature identity gives
   $\delta_{i+1}-\delta_i\ge-c_i^-/(2r_{i+1})$.
3. Put $L=\lfloor x^{1/3}\rfloor$. The differences of $X_i^{1/3}$
   tend to zero by the difference-of-cubes identity. Hence $L=o(i)$,
   and uniformly within $L+2$ indices of $i$, heights are $(1+o(1))x$.
   The preceding lower bound on $\Delta\delta$ is therefore
   $-o(1/x)$ uniformly there. Over the next $L$ positions,
   $\delta_j\ge\delta_i-o(L/x)$, and over the preceding $L$,
   $\delta_j\le\delta_i+o(L/x)$. Each block average telescopes
   to $o(x^{-1/3})/L$. Together these give $|\delta_i|=o(x^{-2/3})$.
4. Now $e_i=d_i^2/x+y\delta_i=o(x^{1/3})$. Every term of $R_i$
   is $o(x^3)$, while $yS_i\ge-1$ eventually. Apply the checked
   weighted theorem. In the exact quadratic case the leading
   coefficient is positive by positivity and arbitrarily large jumps.
   Transfer the conclusion back using $X_i/W_i\to c$.

For example, for $i\ge1$ round
$A_i(1+(3/2+\sin(10\log i)/4)/i)$ to the nearest positive integer.
Summing logarithms gives $W_i\asymp i^{3/2}$ since the oscillatory
sum differs from its bounded integral by a bounded amount (integrable
absolute derivative). The smooth correction has first derivative
$O(i^{-2})$, so $Q_{i+j}=1+(3/2+\sin(10\log i)/4)/i+O(i^{-2})$
for $j=0,1,2$. The form vanishes on equal arguments. Hence
$S_i=O(i^{-2})$, and the criterion applies. Finite initial choices
do not affect it.

## Why arbitrarily many reversals can be cheap (paper)

For every finite number of edges and every positive tolerance we can
choose a sufficiently late start and a single initial input so that
the whole window passes, $|B_i-1|$ and $|r_i-1|$ are below tolerance,
the signs alternate, all three-by-three Hankel determinants vanish and
all adjacent gcds equal one. This construction changes the seed and
the start with the requested length.

Choose a large even $a$, and alternate $u=a^2+1$ and $v=(a+2)^2+1$.
They are odd and coprime since their difference is $4(a+1)$ and
$\gcd(a^2+1,a+1)\mid2$. For a row $x,y,x$ the next denominator is

$$b'=x(b^2+1)/y-b.$$

Choose $b$ congruent to the positive displayed square root of $y-1$
modulo $y$. This guarantees integrality. To impose all conditions
successively, let $M_j$ be the product of the first $j$ middle heights.
After $j$ conditions, vary the initial denominator by $M_j t$.
At step $k<j$ the current difference $D$ is a multiple of
$M_j/M_k$, and the next difference is
$(D/y)(2xb-y+xD)$. Let $p$ be the pending
middle height at step $j$. When $y=p$ the factor $2xb-y+xD$ is a unit modulo $p$ since
$D$ is divisible by $y$ and $b^2=-1$ modulo $y$. When $x=p$ the
factor is $-y$ modulo $p$, again a unit. Thus at step $j$ the
difference is $t$ times a fixed unit modulo $p$. One can impose
the next residue and retain a progression of stride $M_{j+1}$.
This argument works for composite heights.

For the real bounds, start at normalized terminal value one and
iterate $T_i=\sqrt{(y/x)T_{i+1}}$ backwards. All targets lie between
$u/v$ and $v/u$ by induction. Choose the initial denominator in the
progression within one stride of $A_n T_0$. With the length and
heights fixed, the initial normalized error tends to zero as
$n\to\infty$. The exact normalized update is
$(x/y)B_i^2-B_i/A_i+(x/y)/A_i^2$, so every error tends to zero
by finite induction. The remaining height and size conditions hold
for large starts. The charge signs alternate since $\delta_{i+1}=
-\delta_i\ne0$ and $c_i=-\delta_i(4r_{i+1}+\delta_i)$.
Rows one and three of the Hankel matrix coincide.

## Reproduction and limits

Run `python3 plateau.py` and `python3 -m unittest test_plateau`.
The modular graph carries $(x,d,b)$ across interval boundaries and
branches over every solution of a singular linear congruence. Among
moduli 2, 3, 4, 5, 7, 8, 9, 11 and 13 all pairs of arbitrarily long
runs survive individually except the parity exclusions at even moduli.
Pairwise compatibility misses the three-run obstruction. A fixed finite
set of moduli can always be evaded at the residue level by taking all
heights congruent to one and second differences divisible by their
common multiple, with denominator state one. This is a modular control.

All 19 height controls and the 65,536-height staircase pass the algebra
checks. For 16 lifted prefixes at start 9 the tests check 64 input
signs and 13 nonzero third differences satisfying the remainder bound.
The alternating construction checks 8, 64 and 256 edges at respective
precisions $2^{-4},2^{-8},2^{-16}$. The final example starts at 37.
Its initial denominator is represented exactly as a shifted integer
plus an offset. Replay uses exact residues and outward-rounded bounds
for $B_i$. A shorter case is independently replayed with full integers.

These finite examples rule out charging a determinant or gcd gain to
every fixed number of reversals. They give no infinite path. The
open issue is controlling variable intervals and oscillations at a
**fixed** origin when the weighted hypotheses fail.
