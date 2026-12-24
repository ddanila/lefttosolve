# Signed curvature of a hypothetical rational path

**Erdős 263(i) remains open.** Write $A_i=2^{2^i}$ and $B_i=b_i/A_i$.
Assume positive integer inputs, $A_i/b_i\to1$ and a rational reciprocal sum.
[CurveInput263.necessary](CurveInput.lean) gives one infinite
[window path](Frontier.lean) of integer heights $X$ on which either

* both signs of the local defect occur infinitely often, or
* the defect is eventually positive, $B_i>B_{i+1}>1$ eventually,
  and the heights eventually satisfy
  $$X_{i+1}>X_i,\qquad X_iX_{i+2}<X_{i+1}^2,\qquad
    (X_{i+1}-X_i)^2>X_i.$$
  In particular there is an $m$ with $9X_{m+k}\ge(k+2)^2$ for all $k\ge0$.

All statements through the finite rounding and interval inequalities
below are checked in Lean. The asymptotic extensions are paper arguments.

## Sign and growth (Lean)

For $(x,y,z,w)=(X_i,X_{i+1},X_{i+2},X_{i+3})$, define
$r_i=y/x$, $\delta_i=r_{i+1}-r_i$ and

$$F_i=x^2(2yw-z^2)-(2xz-y^2)^2,\qquad
c_i=F_i/(x^2y^2)=2r_{i+1}(\delta_{i+1}-\delta_i)-\delta_i^2.$$

[Curvature](Curvature.lean) identifies $16F_i$ with the first iterated
[defect](DefectTower.md) restarted at $i$, so $F_i\ne0$ eventually.
Uniqueness of the edge ratio transfers the arbitrarily large upward
jumps of the scaled orbit to this same path by constant rescaling.

[SignRigidity](SignRigidity.lean) uses $r_i\to1$.
If $c_i<0$ eventually, then $r_i\le2r_{i+1}$ implies
$\delta_{i+1}/r_{i+1}<\delta_i/r_i$. This decreasing sequence tends
to zero, so $r_i$ increases strictly to one from below. This contradicts
the upward jumps. If $c_i>0$ eventually, $\delta_i$ increases strictly
to zero. Hence $r_i$ decreases strictly to one from above.

[CurveGrowth](CurveGrowth.lean) uses the integer step $d=y-x$.
If $d^2\le x$, then $xz<y^2$ gives $z-y<d+d^2/x\le d+1$.
The next step is at most $d$. This propagates forever since the heights
increase, contradicting unbounded jumps. The resulting bound $d^2>x$
yields the displayed quadratic lower bound by induction.

For the input claim let $Q_i=b_i^2/b_{i+1}=B_i^2/B_{i+1}$.
The exact edge gives
$$Q_i-r_i=(b_i r_i-z/x)/b_{i+1}.$$
On the positive branch [CurveInput](CurveInput.lean) proves eventually
$1/(2b_i)<Q_i-r_i\le8/b_i$ and $16b_i<b_{i+1}$. Thus $Q_i$ strictly
decreases. The ratios $f_i=B_i/B_{i+1}$ satisfy $f_{i+1}<f_i^2$ and
tend to one. Any late value at most one forces all subsequent values
to stay below a fixed number less than one. Hence $B_i>B_{i+1}>1$.

## Third differences

Set $e=z-2y+x$ and $h=w-3z+3y-x$. The checked expansion is

$$ F_i=2x^2yh-6x^2de-5x^2e^2+4xd^3+4xed^2-d^4. $$

[CurveCost263.rounding](CurveCost.lean) proves for $x>0,d\ge0,F_i>0$

$$4d^3+6x|e|d+4|e|d^2\le 2x^2\quad\Longrightarrow\quad h\ge0.$$

### Small jumps force nondecreasing second differences (paper)

Assume the positive branch and $d_i=X_{i+1}-X_i=o(X_i^{2/3})$.
Put $x=X_i$, $L=\lfloor x^{1/3}\rfloor$. The differences of
$X_i^{1/3}$ tend to zero by concavity, so $X_i^{1/3}=o(i)$.
On $[i-L,i]$ the sum of steps is $o(Lx^{2/3})=o(x)$, uniformly
by monotonicity of $X$. Thus $r_{i-L}-1=o(x^{-1/3})$. Since
$-\delta_j$ is positive and decreasing,

$$ L|\delta_i|\le r_{i-L}-r_i=o(x^{-1/3}),\qquad
 e_i=d_i^2/x+y\delta_i=o(x^{1/3}). $$

The rounding test now applies, so $e_i$ is eventually nondecreasing.
If bounded, it stabilizes at a positive integer by the jump theorem,
giving an eventual quadratic. If unbounded, summing $e_i\ge K$ twice
for each fixed $K$ gives **$X_i/i^2\to\infty$**.
The [exclusion of general eventual quadratics](QuotientProof.md)
uses a separate computer-assisted paper argument pending review.
The dichotomy itself does not depend on that exclusion.

In particular $X_i=O(i^2)$ on the positive branch already forces
an eventual quadratic. Indeed $r_i$ is decreasing, so
$(i-m)\log r_i\le\log(X_i/X_m)=O(\log i)$. Consequently
$d_i/X_i^{2/3}=O(i^{-1/3}\log i)$ and the preceding result applies.
Also $B_i^2>r_i$ on this branch, so eventually
$(B_i-1)\sqrt{X_i}>1/3$ by the step bound and $B_i+1<3$.

**Limit of this method.** Start with $X_1=10,d_1=30$ and
$e_i=20+\lfloor\log_2 i\rfloor$. Then $d_i\sim i\log_2 i$ and
$X_i\sim i^2\log_2(i)/2$ by summation. The expansion divided by
$x d^3$ is at least $4-6xe/d^2+o(1)=1+o(1)$ since $h\ge0$.
This has small jumps, positive late defects and unbounded second
differences. It is an integer height control only. Integrality of
the denominator recurrence would need a separate argument.

## Oscillations and input errors

Write $s_i=r_{i+1}^2-r_i^2$. [CurveCost263.interval](CurveCost.lean)
sums the identity exactly over any $[m,n)$:

$$\sum_{i=m}^{n-1}(c_i+3\delta_i^2)=
 s_n-s_m+\delta_m^2-\delta_n^2.$$

Thus for $s_n\le s_m$ the negative parts $c_i^-=\max(0,-c_i)$ pay
at least $3\sum\delta_i^2+\delta_n^2-\delta_m^2$ (Lean).

### An input-only equivalent for finite cost (paper)

On either branch, writing $\Delta$ for the forward difference,

$$\sum c_i^-<\infty\quad\Longleftrightarrow\quad
\sum |c_i|<\infty\quad\Longleftrightarrow\quad
\sum |\Delta^2\log B_i|<\infty.$$

Indeed the interval formula bounds the positive parts and the sum of
$\delta_i^2$ whenever the negative parts are summable. The defining
formula for $c_i$ then gives $\Delta^2r\in\ell^1$. Conversely, for
any bounded real sequence $v$ with $\Delta^2v\in\ell^1$, summing
$\Delta(v_i\Delta v_i)=(\Delta v_i)^2+v_{i+1}\Delta^2v_i$ gives
$\Delta v\in\ell^2$. Thus $\Delta^2 r\in\ell^1$ suffices for
absolute summability of $c$. Taylor's formula with bounded second
derivative on the tail gives the same second-difference criterion for
$\log r$ and for $r$ by applying log and exp in turn.

Finally the edge gives
$\log r_i=2\log B_i-\log B_{i+1}-\eta_i$ with
$\eta_i=\log(1+(b_i-z/y)/b_{i+1})=O(1/b_i)$, absolutely summable.
Taking second differences preserves this error class. The operator
$v_i\mapsto2v_i-v_{i+1}$ on bounded sequences has inverse
$w_i\mapsto\sum_{j\ge0}2^{-j-1}w_{i+j}$, which preserves absolute
summability. This proves the equivalence. Convergence alone supplies
no such summability hypothesis.

Sign changes need not give divergent cost for abstract heights.
For $X_i=i^2+(-1)^i$, $r_i=1+2/i+(1-2(-1)^i)/i^2+O(i^{-3})$,
so $c_i=-16(-1)^i/i^2+O(i^{-3})$ alternates with summable magnitude.

## Exact checks and a failed local implication

Run `python3 curvature.py` and `python3 -m unittest test_curvature`.
The start-4 census through depth eight counts 174 terminal reversals
with seed multiplicities. All have a nonzero three-by-three Hankel
determinant and constant adjacent gcd. At start 5 the valid initial
input 4162207343 and heights $(26,25,26,25,26)$ give defects
$-140505,124899$, zero determinant and all adjacent gcds one. The
next proposed step is $-4$, outside the height band. This refutes
the proposed local implication even on a genuine finite window.

The 19 separate height controls give 1,191 reversals, including 423
with zero determinant. They need not be windows. The remaining
question is whether the exact denominator residues over many reversals
or long runs of constant second difference give a cumulative obstruction.
