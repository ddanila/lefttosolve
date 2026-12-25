# Finite strides and sign changes

**Erdős 263(i) remains open.** Use the [fixed origin](Strides.md)
$X_i=qZ_i+R_i$, $Z_i=P_i/b_i$, with $P_i$ the product before $i$
and $C_i$ that product divided by the corresponding LCM. All scales
use this same orbit. Write $E$ for forward shift and $\Delta_s=E^s-1$.

## What rationality would require

Fix any nonempty finite family $S$ of positive strides and put
$W=\sum_{s\in S}s$. For example, $2,3,5,7$ give $W=17$. Either some
$s\in S$ has $\Delta_s^r X=0$ on a tail for a fixed positive $r$, or
there are arbitrarily large $n$ such that **every** integer
$5n/6\le m\le n$ and **every** $s\in S$ has the following property.

There is an $i$ with $[i,i+14ms]\subseteq J_m=[m,22Wm+10W]$.
For $g(t)=X_{i+st}$ and $h=\Delta_1^{2m}g$ we have

* $h(7m)\ne0$.
* After zeros are deleted, $h(0),\ldots,h(14m)$ changes sign
  **more than $m/32$ times**.
* With weights $w_t=[z^t](1+\cdots+z^7)^{2m}$, let $P,Q$ be the
  weighted sums of the positive and negative parts of $h$. Then
  $$\min(P,Q)\ge 8^m|h(7m)|-4^m2^{\lfloor m/2\rfloor}.$$

[FiniteOscillation.simultaneous](FiniteOscillation.lean) and
[SignChanges.changes](SignChanges.lean) prove these assertions. The
progression can vary with $s,m$. The common run has
$\lfloor n/6\rfloor+1$ scales. There is no uniform starting threshold
as $S$ grows. Vanishing differences give polynomial tails on each
residue class by Newton interpolation. This interpretation is on paper.

At a nonzero entry with $j=i+st$, the existing lattice and remainder
bounds give $|h(t)|\ge G_j\ge C_j$ and
$0<h(t)-q\Delta_s^{2m}Z_j<1/2$ for late scales. Thus these entries
also witness alternating input signs with magnitude at least $C_j/(2q)$.
The sign count in Lean is for integer differences. Separately,
[FiniteStrides](FiniteStrides.lean) proves an input-only alternative
using both signs in one residue per stride, with a common multiplier
$k$. Its irrationality criterion excludes those runs and requires the
[period test](StridePeriod.lean) to fail for each possible tail stride.

## Why switching still forces a fixed order

Call $(m,s)$ flat if $\Delta_s^{2m}X$ vanishes on
$I_m=[8Wm,12Wm+10W]$. Suppose every sufficiently large $n$ admits
one flat pair with $5n\le6m$ and $m\le n$. For the common operator
$D=\prod_{s\in S}(1-E^s)$, the remaining factors after extracting
the flat difference from $D^{2n}$ cost at most $2Wm+2W(n-m)$
forward shifts. Consequently $D^{2n}X$ vanishes from $8Wn$ through
$8Wn+10W$, since $10Wn\le12Wm$. The step to the next start costs
$8W$ and $D^2$ has width $2W$. Its endpoint coefficient is a unit.
Working back from any later window extends the earlier zero interval,
giving one fixed recurrence on the tail.

A frequently flat stride supplies a block of zeros longer than this
fixed recurrence for the corresponding difference. Commutation
propagates those zeros forever. Finite selection supplies at least
one such stride. Subtracting strides and applying Euclid gives the
gcd of any nonempty collection of returning strides. In particular
coprime returns yield an ordinary polynomial tail. This needs coverage,
since an isolated flat window gives no recurrence by itself.
See [FiniteOperator](FiniteOperator.lean) and [FiniteScales](FiniteScales.lean).

In the absence of a tail stride, coverage fails infinitely often.
Every pair in the resulting run admits a nonzero center $j\in I_m$.
Set $i=j-7ms$. Then $i\ge m$ and $i+16ms\le32Wm$ for large $m$.
Subexponential growth gives $M=\max_{0\le t\le16m}|g(t)|<
2^{\lfloor m/2\rfloor}$ uniformly for these progressions.

## Counting reversals

[StrideMass](StrideMass.lean) uses $|P-Q|=|\Delta_8^{2m}g(0)|\le4^m M$
and $w_{7m}\ge8^m$. To count reversals, scan the nonzero entries.
Whenever the sign changes at $t$, insert the cut $c=2t-1$.
Then $A(t)=\prod_c(2t-c)$ makes $A(t)h(t)$ have one weak sign,
even with intervening zeros. For $k$ cuts the distinct distances
from $14m$ give $2^k|A(7m)|\ge k!$.

For $k\le2m$, [SignMask](SignMask.lean) proves
$$8^m|A(7m)h(7m)|\le4^m(48m)^k M.$$
Indeed moving a factor $2t-c$ inside a difference of order $r$
costs a correction $-2r\Delta_1^{r-1}Eg$. Each lost difference
leaves one extra eight-term sum. The two costs per factor are at
most $32m$ and $16m$. [SignDensity](SignDensity.lean) bounds
$(96m)^k/k!$ by $2^{12k+2\lfloor m/16\rfloor}$ for $m\ge64$
using the exponential series. For $32k\le m$ the strict height bound
contradicts the displayed inequality, including equality of exponents.

### Wider windows on paper

For any fixed $0<\varepsilon<2$ one can force more than
$(2-\varepsilon)m$ reversals by allowing a sufficiently wide window.
Here is the argument beyond the Lean constants. Use $B\ge8$ terms per
sum. Take flat intervals $[BWm,(B+4)Wm+(B+2)W]$ and scales
$(B+2)n\le(B+4)m$, $m\le n$. The same transfer works because
$BWn+2Wn\le(B+4)Wm$, and the overlap costs $BW+2W$.
A nonzero center now has offset $(B-1)m$ on its progression.
All indices used are between $m$ and $(2B+4)Wm+(B+2)W$, so
$M=\exp(o(m))$ for each fixed $B,W$.

The central weight is the sum of squares of coefficients of the
$m$th power by symmetry, hence at least $B^{2m}/((B-1)m+1)$.
Each cut costs at most $4Bm$ for multiplication on $[0,2Bm]$
and $2r(B/2)\le2Bm$ for the correction. More explicitly, with
$r+d=2m$ the induction bound is
$B^d2^r(6Bm)^k M$ on support $[0,(B-1)d+Br]$. The correction
replaces $(r,d)$ by $(r-1,d+1)$ and shifts the input by one,
preserving that support. Thus for $k\le(2-\varepsilon)m$,

$$\frac{B^{2m}}{(B-1)m+1}
\le4^m M\frac{(12Bm)^k}{k!}
\le4^m M(12B)^{(2-\varepsilon)m}e^m.$$

Choosing $B^\varepsilon>4e\,12^{2-\varepsilon}$ contradicts this
for large $m$. The run fraction shrinks to $2/(B+4)$ as the
coefficient improves. This gives no near-maximal density on the
original short window.

## Arithmetic at a specified center

[FiniteArithmetic](FiniteArithmetic.lean) gives two tests before
a recurrence has been established.

* Suppose $p\mid P_j$, $p\nmid X_j$, $p\mid X_{j+1}$. All later
  heights vanish modulo $p$, so every positive-stride difference
  at $j$ is nonzero modulo $p$. For every sufficiently large $m$
  with $j\in I_m$, **the same center** forces the mass and reversal
  bounds for all $1\le s\le W$. This includes the first repeat
  of a fresh prime avoiding $q$ as in [Strides](Strides.md).
* Let $p$ be prime, $p\mid P_i$, $p\nmid X_i$, $p^a\ge2m$,
  and $[i,i+(p^a-2m)s]\subseteq I_m$. Flatness forces
  $\prod_{t=i}^{i+p^as-1}b_t\equiv1\pmod p$. Raise the order to
  $p^a$ inside the available interval, collapse modulo $p$, and
  use origin transport. A failed product forces some nonzero center
  within the indicated interval. The power controls the shift,
  while the modulus here is only $p$.

When coverage holds, apply the existing period theorem at the gcd
of returning strides. This also handles inputs with no prime repeats.
Neither test establishes that a violation must occur.

## Controls and unresolved step

Run `python3 -m unittest test_finite_strides` and
`ERDOS263_LONG=1 python3 -m unittest test_stride_switch` from here.
The [new controls](test_finite_strides.py) check all 24 product orders,
the limiting overlap, masks and masses, periods 2, 3, 5, 6, 7, 11,
mixed modes, sparse perturbations, a Newton term exceeding the
height bound, and retained divisors across the 21 origin samples.
The long replay uses the existing 8,192-step alternating construction.

Four separate period-11 words pass exact [CRT replay](moving_phase.py)
on 200 heights starting at index 15. Both adjacent height ratios
and the normalized input enclosures lie within $1/d$ of one for
$d=16,32,64,128$ respectively. Each word evades annihilation by
strides 2, 3, 5, 7 at order 20. These are separate finite starts.
They supply no nested sequence of prefixes.

There is also a general obstruction to relying on growth alone.
The positive sequence $1+i^3+\mathbf1_{i\text{ square}}$ has consecutive
ratios tending to one. No fixed stride gives a polynomial tail, since
on multiples of that stride the bounded residual takes both values
infinitely often. Thus the purely integer argument already forces
common runs for every finite family on this example. The example
does not satisfy any established origin condition here.

The next missing implication is arithmetic. Can one fixed prefix
support all the required reversals while respecting the same
multiplicative transport at each retained prime? A promising test is
to compare overlapping prime-power intervals for different primes
at one center, keeping the exact origin throughout. Even a negative
answer for oscillations would leave the polynomial residue classes
to exclude.
