# Erdős 263(i) — modular windows and local record gains

Let $A_i=2^{2^i}$ and $b_i$ be positive integers with $A_i/b_i\to1$.
This work gives two sufficient conditions for irrationality and a test
using primes from earlier denominators. **The unrestricted case remains
open here.** The final two sections explain what prevents a conclusion.

## A. Integer windows at a prescribed scale

Use the [triple theorem](Global.md). For a hypothetical rational sum
with denominator $q$, put $P_i=\prod_{j<i}b_j$, $T_i=\sum_{j\ge i}1/b_j$
and $X_i=qP_iT_i$. Then $X_i$ are positive integers with
$X_{i+1}/X_i\to1$ and eventually $X_{i+1}\ne X_i$.
A word is a finite list $X_n,\dots,X_{n+k+1}$. On an edge abbreviate
three entries by $u,p,t$ and consecutive inputs by $x,y$. The exact rule is

$$
p(x+y)=ux^2+t,\qquad 2p<x,\quad 0<t<2p.
$$

[Frontier263.necessary](Frontier.lean) proves that for every sufficiently
late start $n$, **all** lengths $k$ admit windows with

* $X_n,X_{n+1}\le2^n$,
* consecutive observations unequal and their ratio in $[7/8,9/8]$,
* $7/8\le b_i/A_i\le9/8$ from $i=n$ through $n+k$,
* the exact edge rule through $i=n+k-1$.

The two initial bounds follow from the subexponential observation
bound with bases $2$ and $3/2$. By [Frontier263.exclusion](Frontier.lean),
it suffices to find arbitrarily late starts each having some length
with no admissible window. This sufficient condition uses a fixed
band and might be stronger than needed.

### Expansion and divisibility

For two inputs $x,z$ sharing the same observation triple, the outputs
$y,w$ satisfy $p(w-y)=(z-x)((z+x)u-p)$. With the bands above and
$A_i\ge18$, the distance after normalizing by $A_{i+1}$ grows by
at least $3/2$, since $(7/4)(8/9)-1/18=3/2$.
[Expansion263.width](Expansion.lean) gives

$$
(3/2)^k |b_n-b'_n|\le A_n/4.
$$

For exact integer division the sufficient modulus is

$$
M=\prod_{i=n}^{n+k-1} \frac{X_{i+1}}{\gcd(X_i,X_{i+1})}.
$$

If the difference at one step is divisible by $(p/\gcd(u,p))M'$, the
difference formula gives an integral output difference divisible by
$M'$. Iterating proves [Modulus263.equivalence](Modulus.lean) for
integer trajectories, even with negative representatives. Band and
positivity checks are separate. A single residue class permits at
most one tracked start if $(3/2)^kM>A_n/4$. Multiple classes can
survive. The argument adapts the shrinking modulus of
[Koizumi, Remark 2 and Algorithm 1](https://math.colgate.edu/~integers/aa28/aa28.pdf)
and [Cook's factorial case](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex)
to a variable prescribed word.

### Exhaustive checks

[frontier.py](frontier.py) takes preimages of integer intervals by
solving quadratic inequalities on $x>2p$, using integer square roots.
It lifts surviving residue classes up to the interval width or final
modulus and checks any remaining divisions directly. The independent
forward search enumerates the two starting observations and first
integer. The next observation must be congruent to $-ux^2$ modulo
$p$ in a band of width $p/4$, so there is at most one continuation.

Both enumerations count initial states, including different scales of
the same observation ratio. Each row gives the counts for $k=0$ onward.

| Start | Counts through first empty level |
| --- | --- |
| 3 | 65, 0 |
| 4 | 294930, 36519, 4683, 715, 92, 29, 3, 1, 0 |

At start 4 the sole length-seven path begins at 72139 with observations
9 through 17. These computations impose no earlier history. Neither
finite start can be assumed to be beyond the unknown convergence threshold.

## B. A record test computed from the inputs

Set $L_i=\operatorname{lcm}_{j<i} b_j$, $W_i=L_i/b_i$. On any interval
$[a,n]$ let $H_i=\max_{a\le j\le i} W_j$ and for a fixed real $C$ put

$$
G_C(a,n)=\sum_{\substack{a\le i<n\\ W_{i+1}-W_i>C}}
\max(0,\min(W_n,W_{i+1})-H_i).
$$

This counts the new heights reached by large steps, clipped at the
endpoint. For example, on $10,5,12,9,11$ with $C=3$, the step from 5
to 12 contributes only one. A return to a previous high contributes
zero. Both endpoints may move.

[LocalGain263.necessary](LocalGain.lean) proves that rationality implies,
for **each** $C$, some $K>0$ and $N$ work for all $n\ge a\ge N$:

$$
 W_n-W_a\le K(1+G_C(a,n)).
$$

Thus intervals where $(W_n-W_a)/(1+G_C(a,n))$ becomes arbitrarily
large at arbitrarily late starts prove irrationality. This includes
intervals of unbounded net gain with all rises bounded by a fixed
constant, regardless of earlier or subsequent jumps. Arbitrarily large
rebounds are allowed if they contribute little to the new heights.

### Transfer from the LCM record argument

This adapts [Will Cook's proof for Problem 243, section on new maxima](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex)
with an endpoint cutoff and a running maximum that can be reset.
Use $U_i=qL_iT_i$ and $g_i=\gcd(L_i,b_i)$. Then

$$
g_i U_{i+1}=b_i U_i-q L_i,\qquad
g_i U_{i+1}/U_i\to1,\qquad U_i=qW_i+o(1).
$$

[RecordSeries263.necessary](RecordSeries.lean) establishes the properties
needed for the transfer. The earlier integer gap implies $U_i\to\infty$.
Every late rise has $g_i=1$. At such a rise any divisor of both $L_i$
and $U_i$ also divides $U_{i+1}$.

Fix an integer $B\ge0$. Use sufficiently many late rises with $b_i>B$
to select pairwise coprime factors of a fixed prefix LCM $P>B$. The
[CRT construction](Scale.lean) supplies a progression of starts $t$
with spacing $P$ such that each integer from $t$ through $t+B$ has
a divisor of $P$ larger than $B$. Any rise starting there exceeds $B$.

Write $R_i$ for the running maximum of $U$ since $a$. For a cutoff
$Y$ give step $i$ the credit

$$
c_i=\min\{\min(Y,R_{i+1})-\min(Y,R_i),\ (U_{i+1}-U_i-B)_+\}.
$$

[Records263.localBound](Records.lean) puts the initial progression
start $S$ within one period above $U_a$. Inductively keep the clipped
maximum below or equal to $t+B$ with $t=S+P\sum_{j=a}^{i-1} c_j$.
Crossing this barrier forces a jump $d>B$. Its full size is at most
$P(d-B)$ and the new clipped height gain is at most $d$. Either
branch of the minimum therefore pays for the crossing. It follows that

$$
\min(Y,R_n)\le U_a+P+B+P\sum_{i=a}^{n-1}c_i.
$$

This also holds for the unreset maximum with the corresponding
starting maximum. In particular it recovers a linear lower bound
for Cook's full excess at record steps, by taking $n$ at the first
crossing of $Y$. Every contributing step starts below $Y$.

Now take $Y=U_n$, choose $B\ge qC+1$ and work where
$|U_i-qW_i|<1/4$. Positive integer credit implies a jump of $W$
above $C$. Its clipped new height gain in $W$ is at least
$c_i/(2q)$ since comparing two endpoints loses less than half an
integer. Summation gives the stated bound.

## How earlier primes constrain Route A

[Memory263.persist](Memory.lean) derives from the observation recurrence
that for each $p\mid b_m$ and $i>m$,

$$
 X_{i+1}\equiv b_i X_i\pmod p.
$$

For prime $p$, no later run of $p$ increments can have the same
nonzero residue modulo $p$. In that case the first $p$ starting
values would visit zero, which would force the next value to
remain zero. This applies to irregular jumps of either sign. It
excludes the length-seven survivor above if any of $2,3,5,7$
divides a preceding input.

[Memory263.irrational](Memory.lean) makes this an input-only test.
Write $Z_i=P_i/b_i$. Suppose that for arbitrarily large prime
thresholds and arbitrarily small positive tolerances there are
arbitrarily late blocks of $p$ consecutive differences of $Z$ within
that tolerance of integers having one common nonzero residue modulo
$p$, where $p$ exceeds the threshold and divides a preceding input.
Then the series is irrational. Indeed $X_i=qZ_i+o(1)$. Choose the
tolerance below $1/(4q)$ and $p>q$. Integrality forces the differences
of $X$ to equal $q$ times the approximating integers throughout the
block, contradicting persistence.

## Limits of the two approaches

The following are paper arguments with finite controls. Neither
constructs a counterexample to the conjecture.

**Long windows with prescribed divisors.** Fix any positive integer
$M$ and a record threshold $C$. At start $N$ take
$d=MN$, $U=Nd+1$, $u_j=U+jd$ and $H=\prod_{j=0}^L u_j$.
Use the [finite construction](Reduced.md#why-a-fixed-number-of-consecutive-dyadic-steps-is-insufficient)
on the coarser grid $v_0=kMH-d$. It works when
$4^L MH\le dA_N$ and $A_Nd\ge4(U+Ld)$, as only the initial spacing
changes. For example $L=\lfloor2^N/(4N)\rfloor$ works for large $N$:
$\log_2 H\le(L+1)(N+O_M(1))$, whereas $\log_2 A_N=2^N$.
Also $u_0,u_1\le 2^N$ eventually.

This gives $v_{j+1}=b_jv_j$ and $b_ju_j=v_j+u_{j+1}$ with local
indices. Each $v_j$ is a multiple of $M$ and each $b_j$ is one
modulo $M$. Indeed $u_j\equiv u_{j+1}\equiv1\pmod M$. Each $b_j$
is coprime to $v_j$, since a common prime would divide $u_{j+1}$
and $v_j+d$, hence also $d$, which is impossible. Here $v_j+d$
is divisible by every remaining $u_i$ by grid propagation.

Consequently $L$ inputs give $L-1$ valid Route A edges for large $N$
with relative error at most $4d/U$. They retain the divisibility
constraints from every divisor of $M$. If an LCM is initialized at
$v_0$, it evolves as $v_j$ with no losses. The corresponding observations
$v_j/b_j=u_j-u_{j+1}/b_j$ have all increments above $C$ eventually,
uniformly on the window, since $d\to\infty$ and
$(U+Ld)/A_N\to0$. All their new heights count toward the large gain.
Thus even these exponentially long windows do not force a contradiction
from the fixed divisors and the local record bound alone.

**Why the limit alone cannot force small large-step gains.** One can
choose pairwise coprime $b_n$ within $\sqrt{A_n}+1$ of $A_n(1+2/n)$
for every sufficiently large $n$. Start with ones. At each step let
$s$ count distinct primes in the prefix product. Since $s!\le P_n$
and $\log P_n=O(2^n)$, one has $s=o(2^n)$ uniformly for the indicated
size bounds. Inclusion-exclusion in an interval of $H$ integers gives
at least $H2^{-s}-2^s$ coprime choices, positive for
$H=\lfloor\sqrt{A_n}\rfloor$ late enough. Here $L_n=P_n$ and
$P_n/A_n\sim c n^2$ for a positive constant $c$ by telescoping the
main factors and summing the rounding errors. Also
$W_{n+1}/W_n=b_n^2/b_{n+1}=1+2/n+O(n^{-2})$. Hence every late
increment exceeds any fixed $C$. The series is irrational by our
[smooth criterion](Rate.lean), but the local gain test alone will
never detect it.

**What remains.** The coarser grid freely initializes $v_0$. An actual
path must have $b_N X_N-X_{N+1}=qP_N$ for one fixed $q$ and the
actual preceding inputs. In particular with $D_N=b_N X_N-X_{N+1}$
and $h=b_{N-1}$, the previous step requires
$h^2\mid D_N+hX_N$, with the resulting quotient equal to $X_{N-1}$.
These conditions iterate back to the same initial state. No estimate
here excludes all such joint extensions. A way forward is to intersect
these backward divisibility constraints with the forward intervals
while retaining the increasing prefix product.

## Replay

From the repository root with the [prepared environment](README.md#replay-and-attribution)
run

```sh
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-routes.sh")
cd problems/erdos263
python3 test_reduced.py
python3 test_orbit.py
python3 test_global.py
python3 test_routes.py
python3 frontier.py
z3 orbit.smt2
z3 global.smt2
z3 routes.smt2
```

The updated replay also checks the 16 reports in [History.md](History.md).
The original replay covers the 50 previous reports, the existing
scale theorem and 20 new axiom reports. The four Python suites have
30 tests. Each SMT file returns four unsatisfiable queries and a
satisfiable control. These checks cover research modules and finite
examples. No unrestricted proof is being submitted.
