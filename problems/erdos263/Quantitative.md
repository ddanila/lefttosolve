# Erdős 263(i) — how long must cancellation wait?

The unrestricted proof remains open. This round gives a quantitative
restriction at certain arbitrarily late starting indices. One index
works for every horizon. It also gives a second restriction at minima
of the reduced numerator and a precise fixed-seed reformulation.

## One product, two kinds of loss

Put $A_i=2^{2^i}$ and assume $A_i/b_i\to1$. Suppose the reciprocal sum
is rational. Write $T_i=\sum_{j\ge i}1/b_j=u_i/v_i$ in lowest terms,
$L_i=\operatorname{lcm}_{j<i} b_j$, $U_i=qL_iT_i$ for a fixed positive
integer $q$ clearing the series denominator. Define

$$
r_i=b_iT_{i+1}/T_i,\quad
g_i u_{i+1}=b_i u_i-v_i,\quad g_i v_{i+1}=b_i v_i,\quad
f_i=\gcd(L_i,b_i).
$$

[Joint263.necessary](Joint.lean) supplies the same tails and positive
integer observations throughout the argument. We have $r_i\to1$,
$g_i u_{i+1}=r_i u_i$ and $f_i U_{i+1}=r_i U_i$.
The error controlled here is $r_i-1$. A tolerance on $b_i/A_i-1$
does not automatically give the same tolerance on $r_i-1$.

Take $H_i=u_i U_i$ and $c_i=g_i f_i$. Choose $m$ minimizing $H$ on
a tail starting at any prescribed $N$. The natural numbers are
well ordered. For every $n\ge m$,

$$
H_n\prod_{i=m}^{n-1} c_i=H_m\left(\prod_{i=m}^{n-1}r_i\right)^2.
$$

For $n=m+L$, $r_i\le R=1+\varepsilon$ on this interval, and $D\ge2$,

$$
D^{\#\{i\in[m,n):c_i\ge D\}}\le\prod_{i=m}^{n-1} c_i
\le\left(\prod_{i=m}^{n-1}r_i\right)^2\le R^{2L}.
$$

[Budget.lean](Budget.lean) proves the identity, event count, threshold
and logarithmic form. For $R>1$ all $L<\log(2)/(2\log R)$ give
$g_i=f_i=1$ throughout. Strictness matters at equality. One extra
lossless step is needed for the final outgoing jump in
[BarriersJoint263.characters](BarriersJoint.lean). It gives backward
divisibility and the Jacobi identity at every eligible divisor.
At the first step, if $u_m>1$ and $R^2<2$, $r_m\ge1$ by minimality.
Equality would force $u_m\mid v_m$. Hence $u_{m+1}>u_m$ and
$\varepsilon u_m\ge1$ by [Joint263.rise](Joint.lean).

### The cost of losing a prime

Suppose $p$ divides some $b_j$ with $j<i$, divides $v_i$ and does
not divide $v_{i+1}$. Then $p^2\mid g_i$ and $p\mid b_i$ by
[the square-loss lemma](Reduced.lean), so $p\mid f_i$. Therefore
$p^3\mid c_i$ and, for $m\le i<m+L$, $p^3\le R^{2L}$.
Taking $L=i-m+1$ bounds the first possible exit time. The power
three is sharp for local data. Starting at $2/3$, subtract $1/2$
then $1/10$. The second transition is $1/6\to1/15$, with $g=4$
and $f=2$. Starting directly at $1/6$ would instead give $f=1$.

### A different minimum controls small prime factors

[BarriersJoint263.primeBound](BarriersJoint.lean) takes an index $m$
minimizing **$u$ alone** on a tail, with $u_m\ge2$. Assume
$r_j\le1+\varepsilon$ for **every** $j\ge m$, $0\le\varepsilon<1$.
For every prime $p\mid v_m$,

$$
2\le\varepsilon(u_m+p-1).
$$

Indeed $u$ escapes to infinity. Before the first crossing of $u_m+p$,
the [finite barrier](Reduced.md) forces a jump of at least two or a
loss costing $p^2$. The loss would imply
$2(u_m+p)\le p^2u_m\le g_j u_{j+1}<2u_j$, impossible. Immediately
before the jump $u_j\le u_m+p-1$, which proves the bound. Thus if
$\varepsilon u_m\le2-\delta$ with $\delta>0$ and $\varepsilon>0$,
every prime factor is at least $1+\delta/\varepsilon$.
The two minimizing indices need not coincide.

### A longer interval at the same product minimum

[Longer263.repeated](Longer.lean) proves that eventually every prime
of $g_i$ also divides $f_i$. Indeed $g_i\mid b_i^2$, and a prime of
$g_i$ divides $v_i$ by the numerator equation. Since $v_i\mid qL_i$,
such a prime either occurs in $L_i$ or divides $q$. The latter case
can cause an exception only on its first appearance in the inputs.
There are finitely many prime factors of $q$.

It follows that, at every sufficiently late product minimum, **all
reduced cancellations are excluded when $R^{2L}<4$**. Otherwise
$g_if_i\ge p^2\ge4$ at some step. This extends the interval on which
the reduced recurrence and its signed-jump congruences are available.
It allows $f_i>1$ when $g_i=1$. The numerical thresholds below are
strict, with no rounding of logarithms.

## Dynamics from one fixed state

[Seed263.single and unique](Seed.lean) show that $(b_n,X_n,X_{n+1})$
fixes at most one continuation in the bands of [Frontier](Frontier.lean).
Here $X$ denotes the **unreduced** observation. The next value is
congruent to $-b_n^2 X_n$ modulo $X_{n+1}$ in an interval of width
$X_{n+1}/4$. This leaves at most one value and hence at most one
next input.

[Seed263.target](Seed.lean) proves an equivalence with the original
unrestricted irrationality statement. It suffices to show that at
arbitrarily large starts no infinite band path has $A_i/b_i\to1$.
For the converse, a path supplies a witness for every late triple,
so the [triple theorem](Global.md) already gives rationality if the
input limit holds. One need not separately disprove the observation
limit. There are finitely many initial triples at each fixed start.
No bound on all their continuation lengths is established here.

### What the signs and losses must do

The next statements concern the actual reduced observations under
rationality, obtained from [Joint263.necessary](Joint.lean). They need
not equal the $X_i$ in a candidate path.

* Eventually nonpositive differences contradict $u_i\to\infty$.
  If $u$ is eventually nondecreasing then $g_i=1$ eventually by
  $r_i<2$, and equality of successive $u_i>1$ contradicts reduction.
  Positive increments must then be unbounded by the jump/loss
  alternative in [ReducedSeries](ReducedSeries.lean).
* If there are infinitely many negative differences, distinguish
  bounded and unbounded upward jumps. [BarriersJoint263.drops](BarriersJoint.lean)
  proves that under an eventual upper bound $K$ on upward jumps,
  for every $D$ there are arbitrarily late $i$ and primes $p>D$
  disappearing from $v_i$ with $p^2\mid g_i$ and
  $D u_{i+1}<\min(u_i,i)$. In particular both relative and linear
  lower bounds fail along a common subsequence. The argument uses
  $u_i\le(K+1)i$ eventually and chooses $p$ large compared with
  both $K$ and $D$. This excludes bounded absolute jumps.
* For consecutive lossless transitions let $d=u_{i+1}-u_i$,
  $e=u_{i+2}-u_{i+1}$. An exact reversal $e=-d$ is impossible if
  any odd divisor of $u_{i+1}$ has Jacobi symbol $-1$ at $-1$ and
  $d$ is a unit there ([noReverse](BarriersJoint.lean)). In particular
  a prime $3\bmod4$ suffices. For a reversal with differing magnitudes
  $d=s$, $e=-t$, the required condition modulo any odd prime not
  dividing $st$ in the middle observation is that $-st$ be a square.
  These tests can allow a sign change. When the following step cancels,
  the outgoing difference must instead be $g_{i+1}u_{i+2}-u_{i+1}$.

Finally [BarriersJoint263.excess](BarriersJoint.lean) gives, for fixed $m$,

$$
2\sum_{i=m}^{n-1}\log r_i-\sum_{i=m}^{n-1}\log(g_if_i)
=\log(H_n/H_m)\longrightarrow+\infty.
$$

This rules out a bounded subsequence of the compensated growth for
an actual putative rational orbit. Density zero of the exceptional
steps alone supplies no such subsequence. The unresolved cases include
unbounded upward jumps, and bounded upward jumps accompanied by the
severe drops above. The existing [LCM record inequality](Routes.md)
controls new heights of $U$, whereas the jump dichotomy concerns $u$.
Without controlling $U/u=qL/v$, a jump in one cannot be counted as
a jump of the same size in the other.

### Growth before either loss and the multiplier obstruction

[FirstGain263.first](FirstGain.lean) removes the prescribed interval
length. Start at any product minimum $m$ so late that $r_i\le11/10$
for all $i\ge m$. There exists $n>m$ such that

$$
\frac54 u_m<u_n\le\frac{11}8 u_m,
\qquad g_i=f_i=1\quad(m\le i<n),
\qquad U_j u_m=U_m u_j\quad(m\le j\le n).
$$

Take the first $n$ where $\prod_{i=m}^{n-1}r_i>5/4$. It exists
because $H_n\to\infty$ and all costs are positive integers. The
overshoot is at most $(5/4)(11/10)=11/8$. Its square is strictly
less than two, so no cost exceeds one through this crossing. The
observations grow in exact proportion until then. This argument
does not assume monotone jumps.

Suppose now that all sufficiently late positive steps of $u$ are at
most $K$. Then [FirstGain263.multiplier](FirstGain.lean) proves

$$
\text{for every }D\in\mathbb N,\quad D u_m<U_m
\quad\text{at every sufficiently late product minimum }m.
$$

Otherwise on the whole crossing interval $U_{i+1}\le U_i+DK$.
Apply the reset record bound in [RecordSeries.lean](RecordSeries.lean)
with cutoff $DK$. Its score is zero, giving
$U_n\le U_m+P+DK$ with $P$ independent of $m$. This contradicts
$U_n>5U_m/4$ once $U_m>4(P+DK)$. Thus the bounded-jump case
requires both severe drops and divergence of $qL_m/v_m$ along
these minima. Equivalently, if this multiplier stays bounded on a
subsequence of product minima, positive jumps of $u$ are unbounded.
This condition does not exclude unbounded jumps.

## Finite controls and scope

[quantitative.py](quantitative.py) uses the centered reciprocal update
from the actual rational seed. At index 8 choose $k=1/\varepsilon$,
$k\le u<2k$, $d=\pm1$, $|s|\le32$ and
$v=(A_8+s)u-(u+d)$. These are reduced and use $q=v$, $L_8=1$
when the prefix is filled with ones. At each step require the input
band $[7/8,9/8]$, $0<|r_i-1|\le1/k$ and $b_i>2g_i u_{i+1}$.
The centered choice is forced since the acceptable interval has width
less than one. This is a reduced-tail experiment. We impose no
$2^8$ bound on the next observation. Run up to six transitions.

| $k$ | Both factors one, guaranteed steps | Reduced only, late guarantee | Seeds | Longest observed | Distinct reduced words | Lossless first pairs | Exact reversals among them |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 5 | 1040 | 3 | 90 | 143 | 29 |
| 16 | 5 | 11 | 2080 | 4 | 220 | 155 | 22 |
| 32 | 11 | 22 | 4160 | 4 | 426 | 203 | 24 |
| 64 | 22 | 44 | 8320 | 4 | 772 | 249 | 22 |
| 128 | 44 | 89 | 16640 | 5 | 1385 | 313 | 22 |

The two guarantee columns require a product minimum and the rate cap
on the entire stated interval. The longer guarantee also requires
passing the initial exceptional indices. Those hypotheses are **not**
inferred from a finite scan. Each word records the initial numerator
and all accepted successor numerators. A lossless pair here means two
initial transitions with $g=1$ on both. Every such single step was
checked by backward division. The script also emits signed jump counts
and both loss counts, which can overlap. A finite initial minimum among
the accepted endpoints is only used to check the finite inequalities.

For the adverse control take the [free grid](Reduced.md) with $u_0=4k+1$
and jump one. It gives $r_i=1+1/u_i$, increasing $H_i=u_i^2$ and both
losses one for the entire prescribed window. Six steps were constructed
directly at index 8 for every $k$. For windows one step longer than
the longer guarantees, the two sufficient grid inequalities already
hold at indices 8, 8, 8, 9 and 10 respectively. The code checks the
parameters for these longer examples, relying on the paper existence
proof rather than constructing their doubly exponential final inputs.
Increasing the length and changing the initial rational can defeat
any fixed finite cutoff in this experiment.

## Sources and dependencies

The upstream Erdős 243 work on [tail minima](https://github.com/lefttosolve2/open-math-agents/pull/232182),
[stable versus growing gcd](https://github.com/lefttosolve2/open-math-agents/pull/232338)
and [monotonicity of the remainder](https://github.com/lefttosolve2/open-math-agents/pull/278399)
concerns conditional reductions. Their positive-increment hypotheses
cannot be imposed on general signed jumps here. We use the minimum
argument on a product and keep both signs in the recurrence.
The logarithmic calculation is related to
[Bado, Theorem 11.1](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243).
It retains the signed logarithms and both losses. The local record
bound uses the [earlier adaptation](Routes.md) of
[Cook's record argument](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex).
The upstream [bounded-visits submission](https://github.com/lefttosolve2/open-math-agents/pull/325362)
uses the existing lemma on the bounded branch. None of the three
conditional reductions is taken as an axiom.

## Replay

From the repository root use the prepared environment in
[README.md](README.md#replay-and-attribution). The route checker now
covers 113 axiom reports, including the 87 from the earlier round.
The six Python suites contain 47 tests. Each SMT file gives four
unsatisfiable queries and one satisfiable control. The equality control
in the new file concerns the abstract product inequality only.

```sh
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-routes.sh")
cd problems/erdos263
python3 -m unittest test_reduced test_orbit test_global test_routes test_history test_quantitative
python3 quantitative.py
python3 frontier.py
for file in orbit global routes budget; do z3 "$file.smt2"; done
```
