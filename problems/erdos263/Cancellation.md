# Forced cancellations, switching weights and limits of the backward test

**Erdős 263(i) remains open.** Hypothetical rationality forces a
simultaneous subset-sum identity starting at almost every index in a
long block. This gives an input-only irrationality test with no slowdown
assumption. A separate theorem gives polynomial tails at any fixed
order under one-sided control. The deeper cubic search shows why
increasing depth alone cannot eliminate the remaining 208 families
with the current projections.

## Exact collisions at the original start

Assume positive integer inputs with $2^{2^i}/b_i→1$ and suppose their
reciprocal sum is rational. Keep the same [fixed representation](OriginSignal.md)
$X_i=qZ_i+R_i$ throughout, with $P_i=\prod_{j<i} b_j$, $Z_i=P_i/b_i$,
$C_i=P_i/\mathrm{lcm}_{j<i} b_j$ and $U_i=Δ^3 Z_i$.

Fix a positive integer $d$. In a finite set $S$ call $i$ a pivot if
two equal-size subsets $A,B$ of $S$ first differ at $i$, and

$$\sum_{j∈A}X_{j+k}=\sum_{j∈B}X_{j+k}\qquad(0≤k<d).$$

Remove their intersection and orient them with $i∈A$. Thus every
other participating index is later. The same signed coefficients
work for all $d$ shifts.

[OriginCancellation.lean](OriginCancellation.lean) proves that a set
$T⊆S$ of nonpivots, with all its shifted entries at most $M$, satisfies

$$2^{|T|}≤(|T|+1)(|T|M+1)^d.$$

Indeed subset cardinality and the $d$ sums must distinguish all subsets
of $T$, since otherwise the first difference gives a pivot in $T$.
This also gives collisions with equal cardinalities when $S$ itself
violates the inequality.

**Density.** For each fixed integer $K$, eventually every
$S⊆[n,Kn)$ has at most $(1+2d)n$ nonpivots. Lean proves this uniform
version using $X_{j+1}/X_j→1$ to bound all shifted entries by $2^n$
and $|T|+1≤2^n$. Consequently on $[N,N+\lfloor εN\rfloor)$ the
number of nonpivots is $o(N)$ for every fixed $ε>0$. To see the
quantifiers, take $n=\lfloor N/L\rfloor$ with any fixed large $L$
and $K>2L(1+ε)$, then send $L$ to infinity after taking the limsup.
This final rescaling is on paper. The density bound permits a growing
family of overlapping relations. It gives no fixed bound on their span.

### What the arithmetic adds

For a late pivot with at least one shift put
$D=\sum_{j∈B}Z_j-\sum_{j∈A}Z_j$. Since $8R_{j+1}≤R_j$, the sum of
any subset of later errors is at most $R_i/7$. Therefore

$$6R_i≤7qD≤8R_i,\qquad
6Z_{i+1}≤7b_iD≤16Z_{i+1}.$$

The second test follows from $b_i R_i=X_{i+1}$, $R_{i+1}<1/2$
and $X_{i+1}≥1$. It uses only inputs. In particular if on infinitely
many scales there is a subset of $[n,Kn)$ with more than $3n$
starts admitting no such equal-size comparison in that subset, the
sum is irrational. This is the Lean theorem `irrational`.

The exact prefix relation also gives, for $D_{ij}=\prod_{i≤t<j}b_t$,

$$qP_i \mid X_i\left(\sum_{j∈A}D_{ij}-\sum_{j∈B}D_{ij}\right).$$

The parenthesis is one modulo $b_i$. The same assertion applies at
each shifted start with shifted sets. Lean proves divisibility by
transporting $X_j≡X_iD_{ij}$ modulo $qP_i$. This also explains its
limitation. For known exact heights it follows automatically from
the edge and origin, so it is useful for filtering proposed input
patterns but does not independently contradict an existing trajectory.

**Example.** Take $F_i=(i+10)^4+(-1)^i(i+10)^2+2^{-i}$ and use the
[coprime rounding construction](OriginScale.md#an-actual-input-outside-one-step-slowdown)
to obtain $Z_i=cF_i(1+O(2^{-2^i/2}))$, $c>0$. Its hypotheses hold
since $F_{i+1}/F_i=1+O(1/i)$. In $[n,5n)$ distinct subsets have
$F$-sums separated by at least $2^{-5n}$. The dyadic parts are distinct
and their total is less than one for $n≥2$. The accumulated rounding
error and $Z_{i+1}/b_i$ are both $o(2^{-5n})$ uniformly on the block.
Hence all $4n$ positions fail the input test eventually. This example
has supercubic growth and unbounded third-difference oscillations.

Conversely, $X_i=(i+1)^2+1_{i\text{ is a square}}$ has adjacent ratios
tending to one and thus the same collision abundance. It cannot satisfy
an eventual nonzero constant-coefficient linear recurrence. Long gaps
force that recurrence to annihilate the quadratic, then an isolated
square contradicts any chosen nonzero coefficient. This control does
not claim the integer edge. It rules out deducing a recurrence from
the collision count alone.

## Adaptive filters

Write $h=Δ^3 X$ and choose an integer $w_i≥2$ separately for each edge.
The [adaptive theorem](AdaptiveWeighted.lean) needs

$$\frac{(-ΔU_i-w_iΔU_{i+1})^+}{C_i}→0.$$

Both windows in each comparison use the same $w_i$. Comparing the
actual moving sequence $U_i+w_iU_{i+1}$ would introduce the extra
term $(w_{i+1}-w_i)U_{i+2}$ in its difference. On any interval the
change in total positive variation caused by this term is bounded
by the sum of its absolute values, with the same weights $1/C_i$.
No cost for switching is needed when comparing locally.

The strictly decreasing error $qU_i-h_i$ transfers the inequality to
the integer heights. Each strict drop in the local comparison costs
more than $1/q$ by prefix divisibility. Lean also bounds the sum of
these normalized integer drops by $q$ times the input budget.
Eventually $h_i+w_i h_{i+1}≤h_{i+1}+w_i h_{i+2}$. The minimum of each
successive pair is nondecreasing. If bounded it stabilizes, which
forces $h$ constant since a strict rise would raise the minimum at
the next step. Otherwise $h,U,Z_i/i^3$ all tend to positive infinity.
The earlier irrationality tests with infinitely many rises of $U$
therefore hold for these adaptive choices too.

For three terms with coefficients $(1,a,b)$, $1<a<b$, the corresponding
monotonicity inequality bounds $h_{i+3}$ below by the average of the
last three values with weights $(1,a-1,b-a)$. Lean proves the integer
dichotomy for any such positive weights via the running minimum of
three values. The input transfer for this three-term version is on
paper by the same decreasing-error argument.

### Reverse sign and higher differences

[AdaptiveOrder.lean](AdaptiveOrder.lean) handles every fixed $r≥0$.
Let $V=Δ^r U$. If $2≤w_i≤B$ and

$$\frac{(ΔV_i+w_iΔV_{i+1})^+}{C_i}→0,$$

then $Δ^{r+4}X$ is eventually zero and $V$ tends to an integer divided
by $q$. Thus absence of a finite limit proves irrationality.
The bound on weights is used here because higher differences of the
approximation error merely tend to zero in this argument. With
$|\text{error}|<1/(4(B+1))$ the combined error is less than $1/4$.
Divisibility and $C_i≥1$ give eventual monotonicity of the local
comparisons for $-Δ^r h$. Escape would force a finite difference of
the positive heights to stay strictly negative. Repeated summation
of integer differences rules that out. This gives a polynomial tail
of degree at most $r+3$ by finite differences, without any assumed
upper growth rate. The one-sided hypothesis is still essential here.

For all orders $s$ and lags $l$, `scales` proves
$Δ_l^s X=(1+E+⋯+E^{l-1})^s Δ^s X$, where $E$ denotes forward shift.
In particular the absolute difference of positive and negative
contributions in a dyadic window of order four or five is bounded
by 8 or 16 times the maximum sampled height. These identities alone
cannot imply exponential growth. The smooth model $\exp(\sqrt n)$
has subexponential growth but dominates every polynomial, and each
fixed-order forward difference diverges by the derivative asymptotics
$f^{(s)}(x)∼f(x)/(2\sqrt x)^s$ and iterated integration. Rounding
changes each fixed difference by a bounded amount.

### Switching can be necessary

Concatenate pulses starting at 1 with increments
$2,-1,1/7$ followed by $n$ copies of $-8/(7n)$, for $n=3,4,\ldots$.
Each pulse returns exactly to 1. Call this sequence $u$.
At the first pair choose weight 2, at the second choose 7, and use
2 elsewhere. The negative part of the weighted increments tends to
zero. Any constant weight above 2 fails at the first pair and 2 fails
at the second. The peak also exceeds the value at any fixed positive
lag by a uniform amount on all sufficiently long pulses.

As in [the previous construction](WeightedBranches.md#why-the-new-criterion-reaches-beyond-every-fixed-lag),
integrate $u$ three times with positive initial data and apply coprime
rounding. The resulting target has cubic order since $1≤u≤3$.
For a supercubic version instead take $u'_i=\log(i+100)-u_i$.
The same weights now give vanishing **positive** parts, while $u'_i→∞$.
Triple summation gives order $i^3\log i$ with relative steps $O(1/i)$,
so rounding gives $U_i=c u'_i+o(1)$ and $C_i=1$. The reverse-sign
criterion at $r=0$ applies. These examples separate adaptive and
constant weights for their respective tests.

## Where the cubic tree stops improving

[BackwardTree.lean](BackwardTree.lean) checks square-root branching,
the existence of an infinite path when paths of every finite length
exist, odd-product sign incompatibility and simultaneous label
intersection. The infinite path proof chooses a child with unbounded
remaining depth at each step. An unexpandable node may be assigned
arbitrary dummy children because the expansion predicate is tested
before taking any step. The [number-field reduction](WeightedBranches.md#global-branch-labels)
and its prime specialization remain paper arguments.

At each depth the local projection allows a single marked square
at the last depth or an odd product of at least three terminal
radicands. The second kind of label survives unchanged at **every
greater depth**. Its marked nodes are allowed to stop even where
locally square, and unmarked subtrees impose no conditions. This
persistence concerns the sieve, with no assertion that the apparent
relation exists over the global field.

[The deeper search](deep_branch.py) represents ordered top pairs by
sparse rows of bitsets, identifying swaps below that pair. The two
half-tree shape counts at depths five and six are 67 and 2,279 per
side. There are 2,595,900 possible ordered labels at depth six.
[Independent checks](deep_audit.py) recompute the finite fields by
brute square tables and enumerate reachable marked sets on labelled
trees. The small-prime grid uses 5, 7, 11, 13, 17, 19 and 31 away
from the support, with 89,415 residue tuples across 210 families
before these tests.

| Depth | Remaining tuples | With a persistent label | Families |
|---|---:|---:|---:|
| 4 | 56,386 | 54,234 | 208 |
| 5 | 56,311 | 56,250 | 208 |
| 6 | 56,295 | 56,295 | 208 |

The 91 additional exclusions do not remove another family.
Even on extending to auxiliary primes through 97, every one of the
208 has a simultaneous multi-mark witness already at depth four.
Thus simply increasing depth with the same primes and projection
cannot exclude another family. A stronger approach must constrain
the global square classes, use additional places or retain more
information from the unmarked branches.

## Reproduction

Run `./check-higher.sh` for the projections, audits, cancellation and
switching tests. [The finite replay](cancellation.py) checks 270 shifted
identities over 21 exact origins, including the signed gap and prefix
modulus. For the longer alternating stress test run

```sh
python3 -c 'from scale_replay import long_origin; print(long_origin(8192))'
```

This constructs one six-bit seed at index 18 and replays its prefixes
through 8,192 edges, with 4,095 negative third differences. It is a
different seed from the 2,048-edge test at index 17. Precision stays
fixed. Neither run gives an infinite example.

The remaining analytic gap is proving an applicable one-sided condition
or showing that the input near-collisions cannot persist along an
integer path. The current proof gives no such implication.
