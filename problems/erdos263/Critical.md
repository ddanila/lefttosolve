# Critical orders and polynomial rigidity

Erdős 263(i) remains open. Two new restrictions apply to a hypothetical
rational solution with the **original** fixed prefix. The first determines
the only possible scale of a small mixed difference. The second forces
every nonpolynomial solution to make large excursions of both signs
at moving even orders.

Write $A_i=2^{2^i}$, $P_i=\prod_{j<i} b_j$, $Z_i=P_i/b_i$,
$C_i=P_i/\mathrm{lcm}_{j<i}b_j$, and $W_i=Z_{i+1}/b_i$.
Under rationality use [the fixed representation](OriginSignal.md)
$X_i=qZ_i+R_i$ with $R_i=X_{i+1}/b_i>0$ tending to zero.
Every integer linear combination of heights from $i$ onward is a
multiple of $G_i\ge C_i\ge1$. Let $D=\prod_{l\in L}(1-E^l)$ with
forward shift $E$, a list of positive lags, length $r$, and counts
$m,h$ of lags 1 and 2. All may depend on the starting index.

## What happens at critical order

[CriticalOrder.lean](CriticalOrder.lean) and
[CriticalShift.lean](CriticalShift.lean) give, uniformly at late starts,

$$|DR_i-(R_i-mR_{i+1})|\le r^2R_{i+2}
\qquad (8r\le A_{i+1}),$$

$$|DR_i-(R_i-mR_{i+1}+(\tbinom m2-h)R_{i+2})|
\le r^3R_{i+3}\qquad (8r\le A_{i+2}).$$

Induct by adding a lag. For lag 1 use the preceding expansion at the
next start, for lag 2 use the earlier [envelope](MovingOrder.lean)
there two steps later, and bound larger lags by monotonicity.
The limits $A_iR_{i+1}/R_i\to1$ and $qW_i/R_i\to1$ follow from the
height ratio and exact error formula.

Along **any subsequence** tending to infinity with $r/A_i\to c$ finite
and $m/A_i\to d$, the first bound gives $DR_i/R_i\to1-d$.
In particular $DR_i\to0$. If $DZ_i/C_i\to0$, then
$DX_i=qDZ_i+DR_i$ is eventually zero by the lattice gap. Thus

$$\boxed{DZ_i/C_i\to0\quad\Longrightarrow\quad DZ_i/W_i\to d-1.}$$

A violation proves irrationality (`CriticalOrder263.irrational`).
For subcritical orders this excludes small negative differences
outside $[-(1+\epsilon)W_i,-(1-\epsilon)W_i]$ eventually along such
a sequence, for every fixed $\epsilon>0$. At $d>1$ the sign reverses.

At $d=1$ the leading term vanishes. The formal theorem
`CriticalShift263.half` resolves the next scale,

$$\frac{DR_i}{R_{i+1}}-\left(\frac{R_i}{R_{i+1}}-m\right)\to\frac12.$$

Indeed $A_i^2R_{i+2}/R_{i+1}\to1$, while
$r^3R_{i+3}/R_{i+1}=O(A_i^{-3})$. The following input version is
a paper corollary. Put $T_i=W_i/W_{i+1}$. Then
$R_i=qW_i+R_{i+1}/b_i$, so

$$R_i/R_{i+1}-T_i=1/b_i-T_i R_{i+2}/(b_{i+1}R_{i+1})=o(1)$$

since $T_i\sim A_i$. If $m-T_i\to s$ is finite and $DZ_i/C_i\to0$,
then $DZ_i/W_{i+1}\to s-1/2$. Exactly at $s=1/2$ this gives a zero
limit and no sign conclusion. Never replace $T_i$ by $A_i$ at
additive precision without a rate estimate.

**Adjacent orders.** The identity $D_{r+1}Y_i=D_rY_i-D_rY_{i+1}$
for unit lags holds separately for heights and errors. When $DR_i$
passes from small positive to small negative, the correct rounding
of $qDZ_i$ changes from ceiling to floor. Both can recover the same
integer on a zero-height difference. No rounding contradiction follows.

## Overlapping windows force a fixed order

[MovingRigidity.lean](MovingRigidity.lean) uses
$S_{n,j}=(1-E)^{2n} Z_j$. For each positive integer $k$ require
eventually at every $n$ that one of these alternatives holds throughout
$[n,15n+9]$,

$$ kS_{n,j}>-C_j\quad\text{for all }j,
\qquad\text{or}\qquad kS_{n,j}<C_j\quad\text{for all }j.$$

The choice can change at each scale. This is `Quiet`. With $k=2q$,
the error in $qS$ is positive on the height side and less than $1/2$.
The lattice gap forces $\Delta^{2n}X$ to have one weak sign on the
window. Here $\Delta=E-1$. Negate the heights for a nonpositive sign.

For $n\le i\le n+9$ use

$$(E^8-1)^{2n}X_i=(1+E+\cdots+E^7)^{2n}\Delta^{2n}X_i.$$

The coefficient at shift $7n$ is at least $8^n$ by pairing each
choice with its complement to 7. All terms have one sign. Yet the
left side has absolute value at most $4^n\max_{[i,i+16n]}X_j<8^n$
eventually, by the ratio limit. Thus the integer $\Delta^{2n}X$
vanishes on $[8n,8n+9]$. The next window begins eight steps later.
Two overlapping zeros and $\Delta^{2n+2}=\Delta^2\Delta^{2n}$
propagate the lower-order zeros indefinitely, formally by strong
induction on the target index. Consequently some **fixed** $2N$
annihilates the entire tail. Newton interpolation gives a polynomial.

Lean also proves that $S_{N,j}/W_j\to-1$ and $C_j$ is eventually
bounded. The last nonzero constant difference is divisible by every
late $G_j$. Thus either failure of the fixed-order limit for every
$N$, or unbounded $C_j$, proves irrationality under `Quiet`.
On paper $C_{j+1}/C_j=\gcd(b_j,\mathrm{lcm}_{t<j}b_t)$, so infinitely
many repeated prime occurrences suffice.

**Unconditional dichotomy under rationality.** If the heights are
not eventually polynomial, infinitely many windows contain both
$S_{n,j}\ge C_j/(2q)$ and $S_{n,j'}\le-C_{j'}/(2q)$.
The window proof uses only $k=2q$. It gives no upper bound on the
number of alternating excursions.

## Arithmetic and collision limits

[CriticalPrime.lean](CriticalPrime.lean) uses mathlib's
`sub_pow_char_pow_of_commute` on linear endomorphisms of sequences.
For $p\mid P_i$ prime, $r=p^a$, stride $l>0$ and $8r\le A_i$, at
all late starts

$$\lceil q(1-E^l)^rZ_i\rceil\equiv
(1-\prod_{t=i}^{i+rl-1}b_t)X_i\pmod p.$$

The operator congruence itself has no size restriction. It includes
$p=2$. After a fresh prime enters $b_h$ with $p\nmid qP_h$,
$X_{h+1}\not\equiv0$. Until its next occurrence at $b_j$ the heights
stay units. From $j+1$ they vanish modulo $p$. Hence a stride crossing
this repeat from $h<i\le j$ forces a nonzero difference. For a prime
that never recurs the product may equal one. In particular the
argument does not force any repeats on a coprime trajectory.

**A counterexample to extracting mixed operators from collisions.**
In each dyadic block $[n,2n)$ choose a prime $n+1<p<2(n+1)$ and
a primitive root $a$ modulo $p$. Set
$X_i=p\lfloor i^3/p\rfloor+(a^i\bmod p)$. Start at $n\ge4$ and
fill earlier indices positively. Then $X_i=i^3+O(i)$, with consecutive
ratios tending to one. The [fibre bound](CollisionMass.lean) gives
$2^{n-o(n)}$ equal-size collisions in a common fibre at any fixed
number of shifts. But on the same block every supported product
satisfies $DX_i\equiv a^i\prod_{l\in L}(1-a^l)\ne0\pmod p$.
[MixedBarrier.lean](MixedBarrier.lean) proves this nonvanishing
implication. Subset relations alone cannot guarantee such an operator.
The construction does not impose the prefix edge.

## Two input families and an adverse trajectory

Put $F_i=\sum_{k=0}^i\binom ik/k!$ and $B_i=\Delta F_i$.
Pascal gives $\Delta^rF_i=\sum_k\binom ik/(k+r)!$.
Thus every fixed forward difference diverges and $B_i/F_i\to0$
by splitting at a large fixed $k$ and bounding the remaining factorial
ratios. Similarly $\Delta^3F_i/B_i\to0$.
For either target $Y$ below, $Y_{i+1}/Y_i\to1$. Use the
[logarithmic rounding construction](FiveRoutes.md) to realize
$Z_i=K Y_i(1+O(1/A_i))$ with positive integer inputs, $K>0$.
Finite initial targets can be changed to ensure positivity.
For order $O(n)$ and indices between $n$ and $O(n)$ the total
rounding error is at most $\exp(O(n))/A_n$.

1. Take $Y_i=F_i-2^{-i}$. On the window above, $r=2n$ gives
   $0<\Delta^r F_j\le (1+1/(r+1))^j/r!=o(2^{-j-r})$ uniformly.
   Thus the moving differences are strictly negative and tend to
   zero. The earlier nonnegative test cannot use these witnesses.
   The new window criterion applies since every fixed even difference
   grows. This sign estimate is asymptotic. For $n=64,128,256$ the
   constant term $1/r!$ alone exceeds $2^{-j-r}$ at the far endpoint.
2. Take $Y_i=F_i+(-1)^i B_i-2^{-i}$. Third differences oscillate
   with unbounded magnitude, since the alternating contribution has
   magnitude at least $B_i$. At $i=n$, take $2n$ lags all equal to 2.
   The even shift preserves parity. With $r=2n$, factor
   $(E^2-1)^r=(1+E)^r\Delta^r$ separately on each smooth amplitude.
   Their combined contribution is at most
   $2^{r+1}(1+1/(r+1))^{n+r}/r!=o(2^{-n}(3/4)^r)$.
   Hence $DZ_n\sim-K2^{-n}(3/4)^r$, with $DZ_n/C_n\to0$ and
   $DZ_n/W_n\to-\infty$. This contradicts the required limit $-1$.
   This example uses the mixed test independently of `Quiet`.

The exact 8,192-edge alternating replay has opposite adjacent unit
differences of magnitude $2^{r-1}|X_0-X_1|$ at every sampled positive
order. A lag of two kills the alternating component. Large excursions
can therefore persist over a finite trajectory without implying a
large initial height. This example does not give an infinite path.

## Literature and next target

- [Flajolet and Sedgewick](https://sedgewick.io/wp-content/themes/sedgewick/papers/1995MellinTCS.pdf)
  use analytic representations for high differences. The prefix
  hypotheses supply no comparable analytic continuation. The two
  explicit Newton examples use finite identities instead.
- [Liu and Pego](https://arxiv.org/abs/1401.8052) study completely
  monotone sequences. The sign transition precludes assuming all
  orders of the remainder have one sign at each late start.
  [Variation-diminishing results](https://arxiv.org/abs/1902.01630)
  motivate positive averaging. Here the exact central coefficient
  gives a lower bound when the window has one sign.
- [Nguyen and Vu](https://arxiv.org/abs/1004.3967) address inverse
  concentration. Even polynomially large concentration as in the
  modular construction need not give the particular product shape.
  [Integer-valued divided differences](https://arxiv.org/abs/2005.08833)
  require arithmetic hypotheses beyond integrality of ordinary
  differences. The prefix congruence only controls retained moduli.

Next test the window argument on separate residue classes for strides
2 and 3. Eventual polynomiality on both sets of progressions would give
one polynomial by comparing on their infinite intersections. Otherwise
explain how both signs can persist simultaneously at several strides
while respecting the exact prefix recurrence. The unrestricted gap is
forcing such restrictions and excluding arbitrary polynomial tails.

Run `python3 -m unittest test_critical` or set `ERDOS263_LONG=1` for the
long replay. The 21 exact short origins cover 674 mixed operators, 426
retained congruences and 194 zero differences. The critical-order
checks bound the omitted tail by a geometric series. The five Lean
modules are included in `check-routes.sh`. The examples, discussion
of prior work and finer input corollary are on paper.
