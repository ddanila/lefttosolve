# A fixed denominator and the third difference of the scaled prefix

**Erdős 263(i) remains open.** The input tests here require only
positive integer denominators and $A_i/b_i\to1$, with $A_i=2^{2^i}$,
to derive necessary conditions under hypothetical rationality.
The sufficient conditions for irrationality impose additional tests
on the inputs. The general quadratic-tail exclusion is not used.

## Input-only tests

Write $P_i=\prod_{j<i} b_j$, $L_i=\operatorname{lcm}_{j<i} b_j$,
$C_i=P_i/L_i$, $Z_i=P_i/b_i$, $Q_i=b_i^2/b_{i+1}$. Empty products
and the empty LCM are one. Define

$$
 H_i=Q_iQ_{i+1}Q_{i+2}-3Q_iQ_{i+1}+3Q_i-1,\qquad
 V_i=\frac{L_i}{b_i}H_i=\frac{\Delta^3 Z_i}{C_i}.
$$

Here $\Delta$ is the forward difference. The equality follows from
$Z_{i+1}=Z_iQ_i$. Only $H_i$ uses four inputs alone. $V_i$ retains the
LCM from the original start. Set $v^-=\max(0,-v)$.

The following implications are checked in Lean.

* [OriginGrowth263.irrational](OriginGrowth.lean) proves irrationality
  if $V_i^-\to0$ and $\liminf Z_i/i^2=0$. Under rationality and the
  first condition, $Z_i/i^2$ must tend to a positive rational or to
  infinity. If $C_i$ is unbounded, only infinity is possible.
* [OriginBudget263.tiny](OriginBudget.lean) proves irrationality if
  arbitrarily late nonpositive $H_i$ occur with arbitrarily small
  $V_i^-$. This includes infinitely many exact zeros.
* [OriginGrid263.necessary](OriginGrid.lean) gives one positive integer
  $q$ such that **every** finite subsequential limit $a$ of $V$ satisfies
  $qa\in\mathbb Z$ and the subsequence eventually lies strictly above
  $a$. A convergent subsequence with infinitely many values at or below
  its limit suffices for irrationality.
* [OriginCubic263.necessary](OriginCubic.lean) applies under the
  different condition $(V_i-V_{i+1})^+\to0$, allowing large positive
  $V_i$. Rationality forces either a positive rational limit for
  $Z_i/i^2$, bounded repetition and eventual positivity of the original
  [curvature signal](Plateau.md) $S_i$, or
  $Z_i\ge i^3/(96q)$ eventually for some fixed positive integer $q$.
  Thus infinitely many negative $S_i$ and $\liminf Z_i/i^3=0$ under
  this condition suffice for irrationality.

These criteria use only the inputs. In particular no small-jump bound
on hidden heights or separate bound on the cubic remainder is required.

## Why the floor gives an exact integer

Assume a rational sum and take the fixed representation from
[Orbit263](Orbit.lean), with $X_i=qZ_i+R_i$, $R_i>0$, $R_i\to0$.
The integer sequence $X$ has arbitrarily large upward jumps, and for
each $i$ there is $G_i\ge C_i$ dividing every $X_j$ for $j\ge i$.
[OriginPath](OriginPath.lean) shows that the same $X$ satisfies the
seed conditions from some point on. This keeps the normalization of
the integer heights fixed when applying the curvature results.

Write $e_i=\Delta^2X_i$, $h_i=e_{i+1}-e_i$.
[OriginSignal](OriginSignal.lean) proves
$h_i-qZ_iH_i=\Delta^3R_i\to0$, so eventually $h_i$ is the unique
nearest integer. Both $e_i$ and $h_i$ are divisible by $G_i$.

[OriginFloor](OriginFloor.lean) resolves the error sign. The edge
gives $b_iX_i-X_{i+1}=(b_0X_0-X_1)P_i$. Also $X_{i+1}/b_i$ shrinks
by at least a factor eight per step eventually, by the height and
input bands. The two formulas for $X_i$ then force $b_0X_0-X_1=q$,
since $Z_i$ stays bounded away from zero. Consequently
$R_i=X_{i+1}/b_i$ and $\Delta^3R_i<0$ eventually. Thus

$$h_i<qZ_iH_i<h_i+1,\qquad
 h_i=\lfloor qZ_iH_i\rfloor,\qquad H_i<0\iff h_i<0.$$

When $h_i=0$, $H_i$ is strictly positive. In particular, under
rationality $V_i^-\to0$ is equivalent to eventual strict positivity
of $H_i$, since every late negative $H_i$ has $V_i^->1/(2q)$.

To divide by the exact repetition factor, the inequality $C_i\le G_i$
by itself would be insufficient. [OriginGrid](OriginGrid.lean) proves
$P_i\mid L_i X_i$ by induction using $b_j\mid L_i$ for $j<i$.
The edge then gives $P_i\mid L_i X_{i+k}$ for every $k\ge0$.
Hence $z_i=h_i/C_i$ is integral and $qV_i-z_i\to0$ strictly from
above. This explains the common grid and the direction of approach.

## What this forces on each branch

On the eventually positive $S$ branch, set $a=Q_i$, $d=Q_{i+1}-Q_i$.
The [exact correction](OriginSignal.lean) is

$$2H_i=aS_i+2(a-1)^3+6a(a-1)d+5ad^2.$$

Eventually $1<Q_{i+1}<Q_i\le2$. The only potentially negative term
is $6a(a-1)d$. [OriginBranches](OriginBranches.lean) bounds
$H_i^-\le6((Q_i-1)^2-(Q_{i+1}-1)^2)$.
[OriginBudget263.total](OriginBudget.lean) combines this with the
integer gap. For every sufficiently late $m$ and **every** $k$,

$$
 \sum_{\substack{m\le i<m+k\\H_i<0}}\frac{b_i}{L_i}
 \le12q\big((Q_m-1)^2-(Q_{m+k}-1)^2\big).
$$

Thus even sparse decreases in $e_i$ have an input-only cost. The
bound still allows infinitely many if the weights decay fast enough.

On the oscillating $S$ branch, [OriginBranches263.oscillating](OriginBranches.lean)
proves that $V_i^-\to0$ forces $Z_i/i^2\to\infty$. Indeed the integer
$e_i$ is eventually nondecreasing. If bounded, it stabilizes at
$a>0$ by unbounded upward jumps. This gives
$2X_{m+k}=ak^2+(2\Delta X_m-a)k+2X_m$ and the limit $a/(2q)$.
The constant quadratic invariant implies $(\Delta X_i)^2\ge 2aX_i$
eventually. Substitution in the curvature expansion forces $S_i>0$,
a contradiction. If $e_i$ is unbounded, twice summing its eventual
lower bounds gives the claimed divergence.

For the cubic alternative use the integral $z_i$ above. The small
downward-change hypothesis makes $z_i$ eventually nondecreasing.
An eventually negative $z_i$ would force $e_i$ to decrease by at least
one every step, contradicting arbitrarily late positive second
differences. Eventual zero gives the quadratic tail. Otherwise
$h_i\ge1$ eventually. Starting at a late positive jump with $e_m\ge0$,
three summations give $6X_{m+k}\ge k(k-1)(k-2)$.
The constant 96 allows for the fixed shift and $R_i\to0$.

## An example (paper calculation)

For $i\ge1$ round $A_i(1+g(i))$ to the nearest positive integer, with

$$g(t)=\big(5/2+\tfrac14\sin(10\log t)\big)/t.$$

Then $Z_i\asymp i^{5/2}$ by taking logs and summing. The oscillatory
sum differs from its bounded integral by a bounded amount because its
derivative is absolutely integrable. For the smooth model
$Q(t)=(1+g(t))^2/(1+g(t+1))$, the derivatives through order three of
$Q-1-g$ are $O(t^{-2-j})$ at order $j$. Rounding adds exponentially
small pointwise errors. With $r=10\log i$, Taylor expansion gives

$$ S_i=2g''(i)+O(i^{-4})
   =2i^{-3}(5-24.5\sin r-7.5\cos r)+O(i^{-4}). $$

Both signs recur since the phase diverges in steps tending to zero.
The correction identity gives $H_i=O(i^{-3})$, so $|V_i|=O(i^{-1/2})$
by $C_i\ge1$. The cubic criterion applies. This example illustrates
the test, with no claim of independence from all earlier criteria.

## Fixed-seed experiments

Run `python3 origin_signal.py` and `python3 -m unittest test_origin_signal`.
For a finite word starting at $s$ use the local prefix from $s$ and
$q_s=b_sX_s-X_{s+1}$. The comparison keeps $q_s$ fixed throughout.
It does not assert rationality of any infinite extension.

* Across 21 origins, 79 exact comparisons include 35 drops, nine zero
  third differences and two positions with $C_i>1$. All floor tests
  passed. The two signs differed three times on a descending arithmetic
  word with zero third difference. For start 12 with
  $b=2^{4096}+1961397396$, the third change is $-832$, the repetition
  is 2 and the adjacent gcd is 8.
* The [alternating construction](Plateau.md) at precision $2^{-16}$
  has $s=37$. For the single 256-edge seed we replay prefixes through
  8, 32, 64, 128 and 256 edges and extend from the first eight. The
  next edge after 256 fails the height band. There are 254 complete
  four-input comparisons and 127 drops. Full input integers are
  represented by a shifted initial integer, modular replay, and
  normalized interval bounds. The alternating signs follow from
  $|h_i|=4|X_{i+1}-X_i|$, the defect identity and the error bounds.
  The input band gives $R_i<1/32$ and $8R_{i+1}\le R_i$ here.
  Adjacent heights are coprime, so $C_i=1$ throughout by prefix
  divisibility. The losses on drops are between
  $(4|X_{i+1}-X_i|-1/2)/q_s$ and $4|X_{i+1}-X_i|/q_s$.
* Separately tuning the seed for lengths 8, 16, 32, 64, 128 and 256
  at this same start yielded respectively 0, 1, 0, 0, 1 and 0 extra
  valid edges before height failure. These examples do not establish
  a minimum required starting size. All six seeds have the same bit
  length. Their different residues matter.

The remaining cases include large or irregular downward changes
of $V_i$ and paths with at least cubic growth. Convergence of $B_i=b_i/A_i$
alone has not supplied the required control of $V_i$.
