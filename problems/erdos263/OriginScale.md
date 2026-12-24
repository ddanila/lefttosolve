# Fixed lags and one global norm sign

Erdős 263(i) remains open. There are two independent results here.
The fixed-lag criterion permits oscillations with unbounded amplitude.
For a hypothetical cubic tail with $A=4$ and $I=27·2^k$, a
computer-assisted argument excludes $k=150$ modulo 180.

## Variation from the original start

Use [fixed-origin notation](OriginSignal.md). In particular
$Z_i=P_i/b_i$, $C_i=P_i/L_i$, $U_i=Δ^3 Z_i=Z_i H_i$ and
$V_i=U_i/C_i=L_iH_i/b_i$. Assume positive integer inputs with
$2^{2^i}/b_i→1$. Rationality of the sum gives a single denominator
$q>0$, heights $X_i=qZ_i+R_i$ and integers $h_i=Δ^3 X_i$,
$z_i=h_i/C_i$. From some index onward $0<e_i=qU_i-h_i<1$.
In fact $e_i$ strictly decreases, by expanding $-Δ^3 R_i$ and using
$8R_{i+1}≤R_i$. So $d_i=e_i/C_i$ also strictly decreases to zero.

For every sufficiently late $m$ and **every** $n≥m$, write
$D(f)=\sum_{m≤i<n}(f_i-f_{i+1})^+$. Then

$$0≤qD(V)-D(z)≤d_m-d_n.$$

This follows termwise by comparing the positive parts before and
after adding $d_i-d_{i+1}$. Each decrease in $z$ costs strictly more
than $1/q$ in $V$. Even many tiny decreases together can overshoot
the integer cost by at most $d_m/q$. See
[normalized](OriginScale.lean).

## A criterion for oscillating inputs

Fix **any** integer $l≥1$. If

* $(U_i-U_{i+l})^+/C_i→0$,
* $Z_i/i^3$ has a bounded subsequence, and
* $U_i≤U_{i+l}$ infinitely often,

then the reciprocal sum is irrational. These are input-only conditions.
Crucially both endpoints use the **earlier** weight in the first test.

Indeed for $j>i$ sufficiently late,
$0<q(U_i-U_j)-(h_i-h_j)<1$. Both integers $h_i,h_j$ are divisible
by the same prefix divisor $G_i≥C_i$. Thus a decrease costs more than
$C_i/q$, forcing $h_i≤h_{i+l}$ eventually. Now
$f_i=Δ^2X_{i+l}-Δ^2X_i$ has difference $h_{i+l}-h_i≥0$.
If unbounded, for any slope $a$ the increments of $Δ^2X$ over $l$
steps eventually exceed $(a+1)l$. Summing separately in each
residue class and then integrating twice gives $Z_i/i^3→∞$.
Otherwise $f$ stabilizes, $h$ becomes periodic of period dividing $l$,
and strict error decrease gives $U_i>U_{i+l}$. This proves the claim.
The complete implication is [OriginScale263.irrational](OriginScale.lean).

For $r=3,4$ the same file proves
$Δ_l^r X_i=\sum_{0≤j_1,\ldots,j_r<l} Δ^r X_{i+j_1+\cdots+j_r}$.
Thus if all fine differences in that interval have one sign and
magnitude at least $a$, then $a l^r≤2^{r-1}\max_{0≤j≤r} X_{i+jl}$
by positivity. Cancellation matters. An alternating third difference
vanishes under every even window. Also the toy heights
$(i+10)^4+(-1)^i(i+10)$ have increasing lag-two third differences
and large one-step drops. They illustrate the growth caveat without
claiming to satisfy the integer edge.

### An actual input outside one-step slowdown

Here is a paper construction. Put $n=i+10$, $F_i=n^2+(-1)^i\sqrt n$,
$A_i=2^{2^i}$ and
$g_i=\sum_{j≥0}2^{-j-1}\log(F_{i+j+1}/F_{i+j})$.
Then $g_i=O(1/i)$ and $2g_i-g_{i+1}=\log(F_{i+1}/F_i)$.
For all large $i$ round $A_i\exp(g_i)$ upward within $2\sqrt{A_i}$
to an integer coprime to the preceding product. Set the finitely many
initial inputs to one. This is possible uniformly since $b_j≤2A_j$
gives $P_i≤A_i^2$ and the number $r$ of distinct prime factors
satisfies $r!≤P_i$, hence $r=o(\log A_i)$. Inclusion-exclusion in
an interval of length $N=\lceil\sqrt{A_i}\rceil$ leaves at least
$N2^{-r}-2^r>0$ choices.

Thus $C_i=1$. The unrounded ratios $Z_{i+1}/Z_i$ equal
$F_{i+1}/F_i$. Summing the logarithmic rounding errors from $i$
onwards gives $Z_i=K F_i(1+O(A_i^{-1/2}))$ for one $K>0$.
Consequently $U_i$ equals
$-K(-1)^i\sum_{j=0}^3\binom3j\sqrt{n+j}$ up to $O(n^2 A_i^{-1/2})$.
The odd subsequence increases eventually, the lag-two changes tend to
zero, and the one-step decreases are unbounded. The criterion applies.

## Root differences in the splitting field

Use the [cubic reduction](CubicObstruction.md) and its necessary
first and second squares. In the depressed cubic $x^3+ux+v$ let
$a,b,c$ be the roots, $d=b-a$, $L=b-c$ and $R=I/A^4$.
After inverting primes over $6A$, the roots are integral and $R$ is a
unit by resultant support. Hence every factor of
$R=(1-d^2)(1-L^2)(1-(L-d)^2)$ is a unit.
For $x_t=(1+t)/2$ with $t=d,L,L-d$, both $x_t$ and $1-x_t$ are
S-units and $2(x_d+x_{L-d}-x_L)=1$. The first square at $b$ gives

$$R=T_b^2(1+3b^2+4u).$$

This descends to the cubic field since the last factor is
$1-(a-c)^2$. Conjugating shows that all three pair factors and all
$x_t/(1-x_t)$ have square class $R$ in the splitting field.
For $δ=(a-b)(b-c)(c-a)$ the two cyclic products of $1±(a-b)$ and
its rotations are $1+3u±δ$, with product $R$. These units are
rational in the cyclic case and lie in the quadratic resolvent
otherwise. The identities also hold for a complex pair. In the
totally real case all distances are below one if $R>0$ and above
one if $R<0$. In particular $R>1$ forces a complex pair.
[RootUnits.lean](RootUnits.lean) checks the ring identities and
unit implications given invertibility. The support and field
arguments remain on paper.

[Lu](https://arxiv.org/abs/2612.01250) treats ordinary exceptional
units. Localization changes the problem. The six boundary lines
$t=±1$ in the two difference coordinates include parallel pairs
and triple intersections with the line at infinity, so one must
verify intersection hypotheses before using
[Wang and Xiao](https://arxiv.org/abs/2604.26497).
The backward step depends on the shift index, unlike iteration of
one rational map in [Padhy and Rout](https://arxiv.org/abs/2601.20264).
None of these comparisons supplies uniformity over the varying fields.

## The sign that must agree at all primes

Choose **one** global $T$ for which the second square exists.
Multiplying its three conjugates gives $N(T)=sR$ for one
$s∈\{1,-1\}$. This sign is shared even if the cubic splits differently
at every auxiliary prime. It distinguishes the two roots because the
degree is odd. At a prime $p≥5$ away from $A I$ with separable reduction,
both successive roots are integral in the local power basis. Indeed the
first square is integral and then so is the second. Clearing a minimal
positive denominator power would give a nonzero element squaring to
zero in the reduced algebra. Thus we can reduce both equations and
the determinant defining the norm.

[The sieve](branch_sieve.py) enumerates the depressed coefficients at
each prime, applies the unit-cycle and finite backward tests, and in
every residue field factor keeps those square roots of $S$ for which
the second equation has a solution. It multiplies their finite-field
norms and divides by $R$ to get the possible signs. Singular reductions
keep both signs at the square-test stage. The following two rows suffice
for the new exclusion.

| prime | $R$ | $(u,v)$ passing unit cycles | possible $s$ |
|---:|---:|---|---|
| 11 | 9 | (5,3), (5,8) | +1 for both |
| 19 | 2 | (7,1), (7,18), (14,9), (14,10) | −1, none, −1, −1 |

[An independent check](test_origin_scale.py) runs $p^2$ edges
from every possible unit, verifies all remaining cubics are rootless,
enumerates all $p^3$ triples for $T$ and checks the determinant norm
of the second radicand for squareness. The latter is equivalent to
squareness in a finite field by Euler's criterion.

Now $I=27·2^k$, $A=4$ gives $R=27·2^{k-8}$.
For $k=150$ modulo 180 the two rows apply simultaneously.
This class passes the [fourth-power test](RepeatedPrime.md) but its
sign intersection is empty. Lean checks the period and contradiction
**assuming the two sign implications**. The tables are computer-assisted.
In the progression $k=2$ modulo 4 this removes one class in 45.
For $A=121$, $I=-27·11^k$, $4∣k$, all 4,620 classes in the tested
period 18,480 survive.

Over all 586 unbounded families we extended the existing periods by
the orders at auxiliary primes through 31 with a nontrivial restriction.
For simultaneous free exponents the test uses the Cartesian product.
It inherits the conservative treatment of leading valuations divisible
by three. Among 210 previously live families the count of allowed
residue tuples falls from 24,165 to 22,450. All 210 still have a
witness. These counts use family-specific periods, not a density.

## Going beyond two squares

[The GP replay](branch_depth.gp) keeps the actual algebraic value at
each node of the [backward tree](CubicObstruction.md). Starting at
$z_0=-a_1$, for $j=-1,-2,-3,-4$ it expands both roots of
$H=a_{j+1}^2+4a_jz_{j+1}$ when square, setting
$z_j=(-a_{j+1}±\sqrt H)/2$. Otherwise it records $H$ and stops
that branch. A surviving path or an odd square subproduct of the
recorded list leaves this test inconclusive.

There is a way to justify simultaneous blocking using only quadratic
extensions, inspired by [Cook's Dedekind zeta approach](https://github.com/wcook04/plectis-erdos/blob/main/lean/ErdosProblems/Erdos243/PaperCompleteR21/SquareSpecialisationUnconditional.lean).
For a nonzero nonsquare $h$ in the cubic field $K$, let $χ_h$ be its
quadratic residue character at good primes. The logarithm of
$ζ_{K(\sqrt h)}(s)/ζ_K(s)$ equals
$\sum_{\mathfrak p} χ_h(\mathfrak p)N\mathfrak p^{-s}+O(1)$
as $s↓1$, by the Euler factors and convergence of higher powers.
The simple poles cancel. Dividing by $\log(1/(s-1))$ gives limit
zero, while a square gives limit one by the pole of $ζ_K$.
Removing bad primes and primes of degree above one changes neither
limit. For a finite list $h_i$, average $\prod_i(1-χ_{h_i})$ this
way. Every nonsquare subproduct contributes zero. If all square
relations are even, each square contributes one, including the empty
product. The positive limit forces a degree-one prime blocking every
branch. Finite truncations suffice by choosing tails below $1/n$ at
$s=1+1/(n+2)$ for the finitely many normalized sums.
[RootUnits263.obstruction](RootUnits.lean) checks this last averaging
contradiction given the limits. The zeta estimates and specialization
to integer edges are paper steps.

At coefficient bound 100, 6,346 irreducible representatives pass the
first square. Of the 6,342 that fail the global second square, local
square tests alone detect 6,143 and sign intersection detects 177 more.
The four global second-square survivors all allow sign −1. All four
are already blocked at depth three. Depth four adds no exclusion here.

## Replay

From this directory run

```sh
python3 scale_replay.py
python3 -m unittest test_origin_scale
python3 branch_sieve.py
GP=/path/to/gp CUBIC_EXTRA_BOUND=100 ./check-cubic.sh
```

The 21 fixed origins give 115 comparisons. A separate six-bit
alternating construction uses one seed at index 17 for all prefixes
of 256, 512 and 1,024 edges. The counts of negative third differences
are 127, 255 and 511. The long replay uses exact modular and interval
checks. Its precision is fixed, so it supplies no infinite counterexample.
The unresolved steps include controlling arbitrary oscillations,
excluding supercubic escape, and handling periodic and polynomial tails.
