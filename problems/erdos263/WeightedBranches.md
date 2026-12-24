# Contracting filters and the third backward obstruction

**Erdős 263(i) remains open.** We get a new Lean irrationality criterion
including some supercubic inputs. Independently, for a putative cubic tail
the third backward equation rules out two whole unbounded exponent
families at leading coefficient 100. This latter conclusion uses a paper
argument over number fields and a Lean-checked finite obstruction.

## A filter that allows large oscillations

Use the [fixed-origin notation](OriginSignal.md). Take positive integer
inputs with $A_i/b_i→1$, $A_i=2^{2^i}$, and write $Z_i=P_i/b_i$,
$C_i=P_i/L_i$, $U_i=Δ^3 Z_i$. For **any fixed integer** $a≥2$ put

$$W_i=U_i+aU_{i+1},\qquad d_i=(W_i-W_{i+1})^+/C_i.$$

[OriginWeighted.lean](OriginWeighted.lean) proves irrationality when
$d_i→0$, there are infinitely many $U_i≤U_{i+1}$, and **either**
$Z_i/i^3$ **or** $U_i$ is bounded above along some infinite subsequence.
The latter option needs no growth bound on $Z$.

Indeed under rationality the [decreasing errors](OriginScale.md)
$qU_i-h_i$ give decreasing $qW_i-f_i$ where $h=Δ^3X$ and
$f_i=h_i+ah_{i+1}$. On every sufficiently late interval $[m,n)$,

$$\sum_{i=m}^{n-1}(f_i-f_{i+1})^+/C_i≤q\sum_{i=m}^{n-1}d_i.$$

Each strict decrease costs more than $1/q$ since both integers are
multiples of the same $G_i≥C_i$. Hence $f$ is eventually nondecreasing.
If it stabilizes, successive differences of $h$ contract by $-1/a$,
forcing them to vanish by integrality. Then $U$ is strictly decreasing.

Otherwise $f_i→∞$. On the monotone tail,

$$a h_{i+2}≥h_i+(a-1)h_{i+1},\qquad
a^2h_{i+2}≥(a-1)f_i+h_i.$$

The first inequality propagates a constant lower bound and the second
forces $h_i→∞$. Thus $U_i→∞$ and [escape](OriginScale.lean) gives
$Z_i/i^3→∞$. This argument works even if $h$ itself keeps oscillating.
The requirement $a≥2$ matters for contraction. The filter with $a=1$
annihilates an alternating sequence.

### Why the new criterion reaches beyond every fixed lag

Here is a paper construction of genuine inputs. First specify target
third differences $u_i=1+y_i$, starting at $y_0=0$ and setting
$y_i+2y_{i+1}=v_i$. For $n≥3$, choose either $B_n=1$ throughout or
$B_n=n$ throughout. On disjoint intervals put

$$v_{n^3+j}=B_n(2-j/n^2)\quad(0≤j<2n^2),$$

and set $v=0$ elsewhere. Downward steps tend to zero. Since they are
at most $1/3$, induction gives $-1/3≤y_i≤v_i+2/3$. The growing gaps
of zeros give $y_{n^3}→0$. For fixed $l≥1$ and $m=n^3$,

$$y_{m+1}/B_n→1,\qquad
y_{m+1+l}/B_n→\tfrac23(1-(-1/2)^{l+1})<1.$$

So every lag has persistent decreases, and $u$ rises at every late
pulse. For the growing pulses the decreases are unbounded.

Choose $F$ with $F_0=ΔF_0=Δ^2 F_0=1$, $Δ^3 F_i=u_i$.
The partial sums of $u$ are of order $N$ for bounded pulses and
$N^{4/3}$ for growing pulses. Indeed each complete pulse has area
$B_n(2n^2+1)$, and summing the recurrence introduces only an endpoint
term of order $O(1+N^{1/3})$. Positivity and two more sums now give
$F_i$ of order $i^3$ or $i^{10/3}$ respectively, with
$ΔF_i/F_i=O(1/i)$. Apply the [coprime rounding construction](OriginScale.md#an-actual-input-outside-one-step-slowdown)
to this $F$. It gives $C_i=1$ and $Z_i=K F_i(1+O(A_i^{-1/2}))$
with $K>0$. Hence $U_i=K u_i+o(1)$. The theorem applies with $a=2$
in both cases. In the second case it is the returns of $U$, even as
$Z_i/i^3→∞$, that yield irrationality.

### A necessary cancellation bound

Take $Y_i=X_i+aX_{i+1}$, so $Δ^3Y_i=f_i$. Over a window of width
$l$ let $w_j$ count triples in $[0,l)^3$ summing to $j$. For any
$m$ define $P=\sum_j w_j(f_{m+j})^+$ and
$N=\sum_j w_j(-f_{m+j})^+$. By the
[third-difference identity](OriginScale.lean),

$$|P-N|≤4\max_{0≤k≤3} Y_{m+kl}.$$

Thus at each dyadic scale both signs must contribute at least
$(P+N-4\max Y)/2$ when the total exceeds that bound. The analogous
fourth-difference estimate for $Δf$ uses quadruples and constant 8.
A large drop between consecutive $f$ values also forces
$C_i≤q(W_i-W_{i+1})$ when positive. These are necessary tests only.
The input limit gives $U_i=o(Z_i)$ via the original ratios, which
does not by itself control $d_i$ or prevent persistent positive escape.

## Global branch labels

Use the [depressed irreducible cubic and its backward recursion](CubicObstruction.md).
Write $a_j=f(α+j)$, $R=I/A^4$ and $S=-a_{-1}a_1$.
Choose the unique sign of $T^2=S$ with $N(T)=R$ in the cubic field.
The two children are now ordered globally. Write
$y=a_{-1}, b=a_{-2}, c=a_{-3}, d=a_{-4}$.

For either $t=±T$ the second radicand is $H_t=y^2+4bt$.
When $w^2=H_t$, the two third radicands are
$G(±w)=b^2+2c(±w-y)$. If only $H_t$ is square, then either a
$G$ is square or **the following product must be square**:

$$H_{-t}G(w)G(-w)=(y^2-4bt)(b^2-2cy)^2-4c^2(y^4-16b^2t^2).$$

This removes the unknown $w$. When both second roots exist, a single
or triple product among the four third radicands must be square.
For $z^2=G(w)$ the fourth siblings have product
$(c^2-2db)^2-4d^2G(w)$. The identities are in
[BranchRelations.lean](BranchRelations.lean).

To justify these alternatives, expand every square in the **global**
field. If the desired depth is reached, mark just that last square.
Otherwise the list of nonsquare terminal radicands must have an odd
square subproduct by the [simultaneous blocking argument](OriginScale.md#going-beyond-two-squares).
Mark exactly those factors. Two marked nodes can never be ancestor
and descendant. This describes one global pattern, up to swapping
siblings below the ordered pair. It does not assume that a single
path works at every prime.

At good primes, reduce the chosen square roots and the product relation
in every factor of the separable cubic. The norm of the oriented $T$
must be $R$ across the factors together. A marked product reducing to
zero is allowed. A globally nonsquare factor can become square locally,
so the test allows a mark even when the local root exists. At singular
reductions we skip the square tests. A pattern must survive at every
place, with coefficient residues allowed to vary. Keeping only the
pattern and sign loses information, so survivors need not lift.

## The obstruction at 13

**If $13$ does not divide the leading coefficient, $R$ cannot be 8
modulo 13.** To see this, reduce the depressed cubic modulo 13.
The seven coefficient pairs with this $R$ are
$(1,±1),(4,±5),(8,0),(9,0),(10,0)$. For all except $(8,0)$ a
backward word of at most three edges is impossible. The remaining
cubic $x(x^2+8)$ is separable. In its quadratic factor use coordinates
$A+Bx$ with $x^2=-8$. The first square is 11, with roots $(0,6)$
and $(0,7)$. Their second radicands are $(7,3)$ and $(0,8)$.
The latter is nonsquare, so only the first branch can work globally.
Its second roots are $(3,7)$ and $(10,6)$, giving third radicands
$(0,5)$ and $(11,3)$. The norms of the three terminal factors are
$5,5,11$, all nonsquares modulo 13. Every odd subproduct fails.

For $A=100$ the [fourth-power test](RepeatedPrime.md) requires $4∣k$
in the high range at 5. Since $5^4=1$ modulo 13, both
$I=-864·5^k$ and $I=55296·5^k$ give $R=8$. This removes **two**
of the 24 live families for this leading coefficient. Other families
at 100 remain.

Lean checks the finite coefficient reduction from modular edges,
the quadratic-factor arithmetic, the contradiction given a reduced
branch relation and the two periodic identities.
[SignTables.lean](SignTables.lean) also checks the previous sign
tables at 11 and 19 and combines them, assuming the reduced edge,
norm, square and root uniqueness conditions. Uniqueness in the
rootless case follows on paper since opposite roots in a cubic field
have opposite norms. The passage from integer tails to global squares
and the specialization of those squares are still paper steps.
The existing character-average lemma can handle any finite list of
marked factors. To connect it to the zeta approach one still needs
the prime ideal character limits and removal of bad and higher-degree
primes, as described in [the previous round](OriginScale.md#going-beyond-two-squares).

## Reproducible checks and limits

Run `./check-higher.sh` here. [The projection](higher_branch.py)
enumerates six shapes at depth three and 56 at depth four for primes
from 5 through 97. [The cover](branch_cover.py) reuses the 586
valuation families and lifts the 210 surviving families. For the
exact counts it uses 5, 7, 11, 13, 17, 19 and 31 away from the support.
Larger periods are explored incrementally until a simultaneous
witness is found or the search is exhausted. A witness exponent is
a residue and can be lifted by adding the period to meet the lower bound.
Each depth is tested separately.

| Test | Core residue tuples | Families surviving through 97 |
|---|---:|---:|
| Previous restrictions before imposing shared signs, on this finer grid | 89,415 | 210 |
| Third step | 59,540 | 208 |
| Fourth step | 56,386 | 208 |

The finer grid counts are not directly comparable to the old 24,165
tuples. Neither of the two simultaneous exponent families at 72 is
eliminated. The earlier treatment of leading valuations divisible by
three remains conservative.

* For $A=4$, $I=27·2^k$, $k≡2$ modulo 4, the small period is 360.
  Of 90 residues, 85 survive depth three and 74 survive depth four.
  For example $k≡42$ passes the third test and fails the fourth
  through the intersection at 7, 13, 17 and 19.
* For $A=121$, $I=-27·11^k$, $4∣k$, all 60 residues in the core
  period 240 survive. A separate refinement at 7, 13, 19, 23, 31
  and the slice $R=48$ at 53 excludes 19 of 2,145 residues modulo
  8,580, including all $k≡692$ modulo 780. This refinement does not
  include every core prime.

[The independent audit](branch_audit.py) builds brute-force square
tables, checks input paths directly and lists labelled prefix-free sets
before encoding them in the common bit order. It reproduces both depth
tables at every core prime, at 23 and at the indicated slice at 53.
The remaining auxiliary primes serve as survivor diagnostics.

The [alternating replay](plateau.py) now lifts a single two-step
fixed point. For alternating heights $x,y$ put $z=x(s^2+1)-ys$.
The cleared equation is $z^2+y^2-xz-xys=0$. Starting with
$s=-a$ modulo $x=a^2+1$ and $s=a+2$ modulo $y=(a+2)^2+1$,
the derivative is a unit modulo each odd coprime factor. Newton lifting
doubles precision each step. The original forward divisibility and
interval checks verify all edges independently. One six-bit seed at
index 17 now covers 256, 512, 1,024 and 2,048 edges, with 1,023
negative third differences at the longest horizon. The 21 shorter
origins still give 115 comparisons.

The main unresolved issue is forcing a usable variation bound from
the original limit or bypassing it. Even under weighted slowdown,
eventual polynomial tails and the branch where both $U$ and $Z_i/i^3$
diverge require additional arguments.
