# Erdős 263(i) — a deterministic test on three denominators

Assume positive integers $b_n$ with $a_n/b_n\to1$, where $a_n=2^{2^n}$.
The following results are verified in Lean. **The unrestricted problem
remains open in this work.** In particular, uniqueness of continuation
does not rule out an infinite continuation at the required scale.

## The triple criterion

For two successive denominators $b,c$ call $(u,p,t)$ a witness when

$$
u,p,t\in\mathbb N_{>0},\quad 2p<b,\quad t<2p,\quad
(b+c)p=b^2u+t.
$$

A triple $b,c,d$ passes if there are witnesses $(u,p,t)$ for $b,c$ and
$(p,t,s)$ for $c,d$ with $t<2s<3t$.

[Triples263.criterion](Triples.lean) proves

$$
\sum_{n\ge0}1/b_n\in\mathbb Q
\quad\Longleftrightarrow\quad
\text{every sufficiently late triple passes}.
$$

There is no shared multiplier or choice of witnesses in this test.
For each fixed pair $b,c$, at most one $d$ passes
([Triples263.deterministic](Triples.lean)). Thus two sequences with
rational sums that share a pair after both thresholds agree forever
from that pair.

**Forward direction.** Put $T_n=\sum_{i\ge n}1/b_i$,
$D_n=q\prod_{i<n}b_i$, where $q$ is a denominator of the sum, and
$X_n=D_nT_n$. These are positive integer observations. Then

$$
b_n X_n=D_n+X_{n+1},\qquad
(b_n+b_{n+1})X_{n+1}=b_n^2 X_n+X_{n+2}.
$$

We have $X_{n+1}/b_n=D_nT_{n+1}\to0$ by the
[remainder bound](Orbit.lean), while $X_{n+1}/X_n=b_nT_{n+1}/T_n\to1$.
Use $X_n,X_{n+1},X_{n+2},X_{n+3}$ in the test. The
[integer gap](Prefix.lean) also gives $X_{n+1}\ne X_n$ eventually.

**Reverse direction.** If $(v,q,w)$ is a second witness for $b,c$,
then $b^2(uq-vp)=wp-tq$. Both products on the right are strictly
between zero and $b^2$. Thus $u/p=v/q$, and $t/p$ is fixed too.
Consequently the rational number $V_n=u/(bu-p)$ is independent of
the chosen triple. The overlapping witnesses give

$$
V_n=\frac1b+\frac{p}{cp-t}=\frac1b+V_{n+1}.
$$

Since $0<V_n\le 2/b_n$, we get $V_n\to0$. The difference from $T_n$
is constant on a tail and tends to zero. This proves rationality.
Finally $d=c^2p/t-c+s/t$ with $1/2<s/t<3/2$, an open interval
of length one for the only possible integer $d$.

**Exact evaluation.** [triples.py](triples.py) finds the closest fraction
to $(b+c-1)/b^2$ of denominator at most $\lfloor(b-1)/2\rfloor$.
A witness has $|u/p-(b+c-1)/b^2|<1/b^2$, and distinct fractions in this
range are separated by more than $4/b^2$. Reducing $u/p$ divides
$t,s$ by the same common factor by the two equations, preserving
the inequalities. The code checks the primitive witness and the
unique rounded continuation, including strict rejection of half ties.
This evaluation algorithm is tested separately from the Lean theorem.

## What becomes of the old prefix constraint?

With $D_n$ as above and arbitrary integers $J_n$, put
$M_n=b_{n+1}(b_nJ_n-D_n)-D_{n+1}$. This uses the opposite sign from
the [earlier defect](Orbit.md) and clears the denominator.
[Windows263.adjacent](Windows.lean) shows that

$$
 |M_i|b_{i+2}+|M_{i+1}|+D_{i+2}<b_{i+1}b_{i+2}
 \quad\Longrightarrow\quad J_{i+1}=b_iJ_i-D_i.
$$

The discrepancy in the conclusion is an integer of absolute value
less than one. The earlier uniform bound $|M_i|\le c b_{i+1}$ with
$c<1$ implies this strict inequality eventually since
$D_{i+1}/b_{i+2}\to0$. Thus for every sufficiently late $m$ and
**all** $k\ge0$ simultaneously,

$$
 M_m=J_{m+2},\qquad J_{m+k}\equiv J_m\prod_{i=m}^{m+k-1}b_i\pmod{D_m}.
$$

These restrictions propagate exactly. They provide no contradiction
by themselves.

## Sparse tests and cumulative cancellation

Fix any $L>1$. Under rationality, $X_{n+1}<L^n$ eventually by the
ratio limit. For $b=b_n,c=b_{n+1}$ take any nonnegative integer $h$
and positive integer $k$ and put $E=(b+c)k-b^2h$. Call this a close
approximation if

$$
 L^n(|E|+2k)\le b^2.
$$

[Sparse263.necessary](Sparse.lean) proves that, uniformly over all close
approximations at sufficiently late indices, $E\ne k$ and $E/k\to1$.
Indeed with $(u,p,t)=(X_n,X_{n+1},X_{n+2})$ we have

$$
 b^2(uk-ph)=pE-tk,\qquad |pE-tk|< L^n(|E|+2k).
$$

Thus $uk=ph$ and $E/k=t/p$. Infinitely many close visits with $E=k$
or with $|E/k-1|\ge\epsilon$ for a fixed positive $\epsilon$ prove
irrationality. The witnesses can vary from visit to visit.

For example, at arbitrarily late indices one can prescribe
$b_{n+1}$ by rounding $(h/k)b_n^2$ to the nearest integer, where
$k\le\sqrt{b_n}$ and $h/k\to1$. Then $|E/k-b_n|\le1/2$ and the
closeness inequality holds eventually for $L=2$ since
$2^n/\sqrt{b_n}\to0$. This paper application assumes the original
limit throughout and imposes no pattern between those visits.

[Charges263.necessary](Charges.lean) gives an additional restriction.
For any $R>1$ there is $N$ such that for every $n\ge N$ and **every**
selection of reduced close approximations within $[N,n)$,

$$
 \prod_{\text{selected }i}\gcd(k_i,b_i^2)<R^n.
$$

To see why, track a divisor $G$ of both $X_i$ and $X_{i+1}$,
initially one. Coprimality and the equality of ratios imply
$Gk_i\mid X_{i+1}$. Thus $G\gcd(k_i,b_i^2)$ divides both $X_{i+1}$
and $X_{i+2}$ by the pair equation. At an unselected step keep $G$
unchanged. This counts overlapping visits without assuming
independence. The final product divides $X_{n+1}$. Exponential growth
along a subsequence would suffice to contradict rationality. The
argument cannot force growth if the factors are all one.

## Separation of raw square ratios

Write $w_i=b_{i+1}/b_i^2$. [Separation263.irrational](Separation.lean)
excludes rationality if, for some fixed $L>1$, there are arbitrarily
late $n$ and $m>n$ with

$$
4\le b_n,\quad 4b_n\le b_m,\quad 2L^{n+m}\le b_n,\qquad
|w_n-w_m|\le\frac{1}{4b_n}.
$$

Indeed $1/(2b_n)< X_n/X_{n+1}-w_n<1/b_n$ holds for a late witness.
The same correction at $m$ is smaller than $1/(4b_n)$. So the
two rational observation ratios would differ strictly, by less than
$2/b_n$. Distinct such fractions are separated by at least
$1/(X_{n+1}X_{m+1})\ge2/b_n$. The indices can be far apart.
For example $L=2$ allows $n+m\le 2^n-2$ eventually by the original limit.

## Quantitative escape on outward runs

Call steps from $n$ through $n+k$ outward if either

* $b_n\ge a_n$ and $b_{i+1}\ge b_i^2$ throughout, or
* $b_n\le a_n$ and $b_{i+1}\le b_i^2$ throughout.

[Escape263.length](Escape.lean) proves that if the sum is rational,
then for every $L>1$, all sufficiently late outward runs satisfy
$2^k<2L^n$. In particular their lengths are $o(n)$ by taking logarithms.
The number of steps is $k+1$. Infinitely many outward runs of length
at least a fixed positive fraction of the starting index give
irrationality.

For a first witness $(u,p,t)$ with $p\ne u$, the integer gap forces
either $(2p+1)b^2\le2pc$ or $(2p+1)c\le2pb^2$. Take $y=b/a$ on
a high run and $y=a/b$ on a low run. Initially $y_n\ge1$ and
$y_{n+1}\ge 1+1/(2p)$. Each further step squares or increases that
lower bound. Hence $y_{n+k+1}\ge1+2^k/(2p)$, forcing $2^k<2p$
when the endpoint lies strictly within a factor two of its target.
For a reduced seed $u/v$ with $u>1$, $bu=v+p$, $2p\le3u$ and a
valid first witness, this yields $2^k<3u$ without any limiting
hypothesis. This is a conditional escape time. It does not bound
how long an inward or rapidly turning orbit can track the target.

## Finite evidence and remaining obstruction

The three [constructed windows](Reduced.md#why-a-fixed-number-of-consecutive-dyadic-steps-is-insufficient)
tested with parameters $(N,L,U,d)=(6,8,7,1),(7,10,19,3),(7,9,13,2)$
pass every triple with cumulative cost one. Perturbing any denominator
after the first two by either sign of one fails at the first affected
triple. The rational seed $73/6167$ exercises successive costs of 7
and 16, giving 112 on their overlap. Its orbit reaches a unit numerator.

The exact [centered search](Orbit.md#exact-finite-searches) tested
79,851 reduced seeds in $(0,1)$ of denominator at most 512 at each
starting index 0 through 4. Maximum steps to an absorbing region or
unit numerator were 11, 10, 7, 3, 0 respectively. All higher shifts
already start below the lower threshold. The longest at index zero was
$298/449$. These bounds apply to seeds at the start of the centered rule.
The rule may begin arbitrarily late for a hypothetical rational sum.

The remaining target is to show that **every** positive integer sequence
asymptotic to the dyadic scale fails at arbitrarily late triples, or to
produce a sequence passing eventually. A key unresolved case is long
inward tracking from above with sparse cancellation. Repeatedly choosing
a fresh finite window cannot produce the required single infinite
trajectory. Conversely, the finite windows preclude a contradiction
based solely on a fixed number of late terms and a fixed relative tolerance.

## Related work and replay

The proof uses the earlier [prefix and reduced-tail dependencies](README.md#replay-and-attribution).
For the eventual centered rule see [Koizumi, Corollary 3](https://math.colgate.edu/~integers/aa28/aa28.pdf)
and [i-qedaudit's formal reduction](https://github.com/lefttosolve2/open-math-agents/blob/999e5ab3567f0a8f3e19a7fc9928c355f22ad062/reductions/Erdos263.erdos_263.parts.i.R1.H2.R1.lean).
Davis's [spacing argument](https://itsdavis.com/solved-conjectures/results/erdos-263-dyadic/spacing/)
also uses integer coordinates for rational tails. His
[quadratic gap result](https://itsdavis.com/solved-conjectures/results/erdos-263-dyadic/quadratic-gap/)
concerns approximation to the reference scale. Here the two-visit
comparison concerns the ratios of consecutive input denominators.
No external approximation theorem or priority claim is required.

From the repository root with the prepared Formal Conjectures environment run

```sh
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-global.sh")
python3 problems/erdos263/test_reduced.py
python3 problems/erdos263/test_orbit.py
python3 problems/erdos263/test_global.py
python3 problems/erdos263/triples.py
z3 problems/erdos263/orbit.smt2
z3 problems/erdos263/global.smt2
```

The Lean replay checks 25 earlier and 25 additional axiom reports.
The Python suites contain 22 tests including exhaustive comparison
of the decoder against all witnesses for $1\le b\le41$ and
$1\le c\le150$. Each SMT file gives four unsatisfiable queries and
one satisfiable control. These are local research checks.
