# Reduced tails and the cost of crossing a block

These are necessary conditions for a rational counterexample to Erdős
263(i). The strongest restriction here still allows an unbounded
sequence of positive jumps. No root proof follows.

## Exact dynamics

Suppose $a_n=2^{2^n}$, the $b_n$ are positive integers,
$a_n/b_n\to1$ and the reciprocal sum is rational. Write

$$
T_n=\sum_{i\ge n}1/b_i=u_n/v_n,\qquad \gcd(u_n,v_n)=1,
\qquad e_n=(b_n-1)u_n-v_n .
$$

By the [prefix argument](README.md#remaining-case), $u_n\to\infty$.
Since $a_nT_n\to1$, the quantity
$r_n=b_n T_{n+1}/T_n$ tends to one. The reduced transition is

$$
g_n=\gcd(b_nu_n-v_n,b_n^2),\quad
g_nu_{n+1}=b_nu_n-v_n=u_n+e_n,\quad
g_nv_{n+1}=b_nv_n.
$$

Indeed $b_nu_n-v_n$ is coprime to $u_n$, so its gcd with $b_nv_n$
is unchanged on replacing $b_nv_n$ by $b_n^2 u_n$, then by $b_n^2$.
In particular $r_n=g_nu_{n+1}/u_n$ and $e_n=o(u_n)$.
Eliminating the denominators at two consecutive steps gives

$$
 b_n^2u_n+g_ng_{n+1}u_{n+2}
 =(b_n+b_{n+1})g_nu_{n+1}.
$$

The cancellation matters. If $p$ is prime, $p\mid v_n$ and
$p\nmid v_{n+1}$, the denominator equation implies $p\mid g_n$.
Then $p\mid b_n$ by the numerator equation, so $p^2\mid g_n$.
For example $1/6-1/10=1/15$ loses the prime 2 at cost 4.

## A finite bound with movable starting index

Let $G_{m,n}=\prod_{m\le j<n}g_j$ and $P_{m,n}=\prod_{m\le j<n}b_j$.
For every $d\mid v_m$ and $j\ge m$,

$$
 d\mid u_j\quad\Longrightarrow\quad d^2\mid G_{m,j}.
$$

In fact $P_{m,j}u_m=v_m s+G_{m,j}u_j$ for an integer $s$ by
iteration, hence $d\mid P_{m,j}$ by coprimality at $m$. Now
$P_{m,j}v_m=G_{m,j}v_j$ and $d$ is coprime to $v_j$.
This also works for prime powers and products. The exponent is sharp
for a single transition. Take $u=1$, $v=d$ and $b=d+d^3$.
The new tail is $d/(1+d^2)$ and $g=d^2$.

**Finite barrier.** Take any $K\ge1$ pairwise coprime divisors
$d_0,\ldots,d_{K-1}>1$ of $v_m$ and put $P=\prod_i d_i$.
If $u_n\ge u_m+P$, either some $m\le j<n$ has
$u_{j+1}>u_j+K$, or $d_i^2\mid G_{m,n}$ for at least one $i$.

Choose $u_m<t\le u_m+P$ with $d_i\mid t+i$ by the Chinese
remainder theorem. Unless a jump exceeds $K$, the first index
at which the numerator reaches $t$ or higher lands in
$[t,t+K-1]$. Apply the preceding divisibility result. This proof
allows arbitrarily large decreases.

**Two consequences with no rate hypothesis.**

1. For every $K,N$ either a positive jump exceeds $K$ after or at $N$,
   or some prime $p>K$ disappears from a denominator at such a step,
   forcing $p^2\mid g_j$. Otherwise arbitrarily large primes persist.
   Indeed the [fresh denominator argument](README.md#a-density-restriction-on-repeated-prime-factors)
   gives late $b_i$ with a prime factor exceeding any fixed cutoff.
   That prime occurs in $v_i$ or $v_{i+1}$ since
   $1/b_i=T_i-T_{i+1}$. A block built from persistent primes
   cannot be visited at all, by coprimality.
2. There are arbitrarily late jumps of at least **two**. Choose a late
   $m$ minimizing $u$ on a remaining tail, with $u_m\ge2$,
   $v_m>1$ and $g_ju_{j+1}<2u_j$ throughout that tail.
   Take any prime $p\mid v_m$. Before the first crossing of $u_m+p$,
   loss of $p$ would give
   $p^2u_m\le g_j u_{j+1}<2(u_m+p)\le p^2u_m$.
   This also excludes loss on the crossing step. A walk rising by
   at most one would visit a multiple of $p$ with $p$ still present.
   More generally the same proof forces a jump above $K$ if $K$
   distinct prime factors satisfy $p_i^2 u_m\ge2(u_m+\prod p_i)$
   for every $i$. There is no general supply of such balanced factors.

[Reduced.lean](Reduced.lean) checks the finite identities, the composite
barrier, the individual prime loss and the lower-envelope argument.
[ReducedSeries.lean](ReducedSeries.lean) derives both numbered conclusions
from a rational sum and the original positivity and limit assumptions.
It uses the merged R4 and R4.H1.R1 results credited in the
[replay notes](README.md#replay-and-attribution). The asymptotic bound and the
finite-window construction below are paper arguments. The backward gap is checked separately in Lean.

## How much cumulative cancellation is necessary?

**Proposition.** Suppose $u_{j+1}-u_j\le K$ eventually for a fixed
integer $K\ge1$. With $G_n=G_{0,n}$ one necessarily has

$$
 \liminf_n\frac{\log G_n}{\log u_n}\ge 2^{1-K},\qquad
 \limsup_n\frac{\log G_n}{\log u_n}\ge 2^{2-K}.
$$

Since $T_m=T_0-\sum_{i<m}1/b_i$, its denominator divides
$\operatorname{lcm}(v_0,b_0,\ldots,b_{m-1})$. Assign each full
prime power of $v_m$ to a single member of this list divisible by
it. This partitions $v_m$ into pairwise coprime factors, each dividing
its assigned member. Ignore unit factors.

Whenever $n\ge m$ and $u_n\ge u_m+v_m$, all but at most $K-1$
of those factors have their squares dividing $G_{m,n}$. Otherwise
apply the finite barrier to $K$ exceptions. The product of the
squares of the nonexceptional factors also divides $G_{m,n}$
by coprimality. For large $m$ the largest $K-1$ list members are the
last $K-1$ denominators, since $b_i/a_i\to1$ and $a_{i+1}=a_i^2$.
Thus for all such $n$,

$$
 G_n\ge G_{m,n}\ge
 \left(\frac{v_m}{\prod_{m-K+1\le i<m} b_i}\right)^2
 =(1+o(1))u_m^2 a_{m-K+1}^2.
$$

Here $v_m\sim u_m a_m$ and $u_m=O(m)$ by the jump bound.
Put $S_m=u_m+v_m$, so $\log S_m\sim\log a_m$ and $S_m$ eventually
increases. Given large $n$, take $m$ with $S_m\le u_n<S_{m+1}$.
Then $m<n$ by $u_n=O(n)$ and $\log u_n\le(2+o(1))\log a_m$.
Since $\log a_{m-K+1}=2^{1-K}\log a_m$, this proves the first bound.
For the second take the first index at or after $m$ with $u_n\ge S_m$.
It exists by divergence and has $u_n<S_m+K$.

In particular, if $G_n=u_n^{o(1)}$, the reduced upward jumps are
unbounded. This is a restriction on the reduced fractions. Unbounded jumps
of the unreduced LCM observations alone do not imply this statement.
The available general identity

$$
 G_n u_n = v_0 T_n\prod_{i<n} b_i
 \sim (v_0/2)\prod_{i<n}(b_i/a_i)
$$

only gives $\log(G_n u_n)=o(n)$. This allows the polynomial cost above.

## Why a fixed number of consecutive dyadic steps is insufficient

The following construction satisfies exact local recurrences on arbitrarily
long finite intervals. It does not construct an infinite rational sum.
Fix a length $L\ge1$ and coprime integers $U,d>0$ with $4d\le U$.
Put $u_j=U+jd$, $H=\prod_{j=0}^L u_j$, and choose $N$ so large that

$$
 a_N d\ge4(U+Ld),\qquad 4^L H\le d a_N.
$$

There are reduced fractions $u_j/v_j$ for $0\le j\le L$ and pairwise
coprime integers $b_j$ for $0\le j<L$ such that

$$
 \frac{u_j}{v_j}=\frac1{b_j}+\frac{u_{j+1}}{v_{j+1}},\quad
 g_j=1,\quad 1\le b_j/a_{N+j}\le1+4d/U.
$$

Start on the grid $v_0=kH-d$ for a positive integer $k$ and iterate

$$
 b_j=1+(v_j+d)/u_j,\qquad v_{j+1}=b_jv_j.
$$

Since $v_{j+1}+d=(v_j+d)(u_j+v_j)/u_j$, the product of the
remaining $u_i$ always divides $v_j+d$. Thus $v_j$ is coprime to
$u_j$ and the recurrence is exact. Each $b_j$ is congruent to one
modulo every later $u_i$. For $i<j$, a common divisor of $b_i,b_j$
would divide both $v_j$ and $b_j u_j$, hence $u_{j+1}$, so it is one.

To select the grid point, put $x_j=v_j/(u_j a_{N+j})$ and $e=d/U$.
Then for $t=d/u_j$ and $s=1/a_{N+j}$,

$$
 x_{j+1}=F_j(x_j)=x_j^2/(1+t)+s x_j,\qquad
 b_j/a_{N+j}=x_j+(1+t)s .
$$

Here $0<4s\le t\le e\le1/4$. Each map is strictly increasing on
the nonnegative axis, sends $[0,1]$ below one, and increases every
value at least $1+2e$. Choose the least $k$ with $x_L\ge1$.
It exists by monotonicity and growth. The first grid value is below
one, so there is a positive predecessor. Its entire orbit lies below
$1+2e$. The two initial values differ by $H/(U a_N)\le e/4^L$.
Each map has derivative less than four on $[0,1+3e]$. Inductively
the two orbits differ at step $j$ by at most $4^{j-L}e$, staying
within that interval. The chosen orbit therefore stays between one
and $1+3e$, proving the bounds.

Both $d$ and $L$ can be large while $d/U$ is small. For example take
$U=N^2+1$, $d=N$, $L=N$ for large $N$. The grid condition holds
because $\log H=O(N\log N)$ while $\log a_N=2^N\log2$.
These blocks allow large jumps at small relative error. They restart
with a freely chosen denominator. A global argument must control
compatibility with the earlier history or use further constraints.

## A sharp backward gap

[Backward.lean](Backward.lean) checks a restriction on local branching.
Fix the same reduced next tail $w/v$. Suppose there are two possible
previous tails with cancellation factor one. If the previous numerators
are $y+h$ and $y$, with $y>1$ and $0<w<2y$, then **$h$ cannot be 1
or 2**. This applies when the previous numerators are close to $w$.
It compares two possible histories, not two successive values along
the same history.

Indeed the two step denominators $b,c$ satisfy

$$
 b^2(y+h)=v+bw,\qquad c^2y=v+cw.
$$

Since $v/x^2+w/x$ is strictly decreasing for positive $x$, we have
$b<c$ for $h>0$. Put $t=c-b$, $x=|hb-yt|$, $Q=y(y+h)$.
Subtraction gives $x^2+thw=Qt^2$. For $h=1,2$ choose $k=2/h$ and
$A=ky+1$, so $A^2-k^2Q=1$. If $t>1$, then $yt<x<At/k$
by $w<2y$ and the norm equation. Thus $R=At-kx$ satisfies $0<R<t$.
The smaller solution is

$$
 t'=R^2/t,\qquad x'=R(Ax-kQt)/t.
$$

Both are integers since $t\mid x^2$, and
$(x')^2+t'hw=Q(t')^2$ by expansion. Replacing $x'$ by its absolute
value and descending yields $t=1$. Now $(y-1)^2<x^2<(y+1)^2$,
so $x=y$ and $w=y$. The second step equation gives $y\mid v$,
contradicting coprimality.

**Sharpness on local data.** For any positive multiple $y$ of six, take
$w=y-1$, $b=2y+1$, $c=2y+4$, $v=2(2y+1)(y+1)(y+2)$.
Then $\gcd(w,v)=\gcd(y-1,36)=1$, and both equations hold with
$h=3$. The fractions $(y+3)/(v/b)$ and $y/(v/c)$ are reduced
since any common divisor would divide both $w$ and $v$.
Both predecessor numerators divided by $w$ tend to one.
These examples concern the local equations only. For a late upward
step, $g=1$ follows from $g u_{n+1}<2u_n$. Thus for a fixed sufficiently
large reduced next tail, among the three possible preceding numerators
$w-1,w-2,w-3$ at most one works. For that numerator the positive step
denominator is unique by strict decrease. This restricts backward search
through small upward steps. It gives no such control of a large jump.

## Replay and next question

From the same prepared Formal Conjectures environment as the
[series replay](README.md#replay-and-attribution), run

```bash
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-reduced.sh")
scripts/capped.sh python3 problems/erdos263/test_reduced.py
z3 problems/erdos263/reduced.smt2
```

The Lean replay checked ten axiom reports. The six Python tests include
a sharp composite loss and exact finite orbits. The SMT results should
be four unsatisfiable queries and a satisfiable equality control.
They check local inequalities only.

The next obstruction is compatibility of successive blocks. For example
any cancellation-free predecessor must have $b\mid v$ and
$b^2\mid v+b u$ for the current tail $u/v$. A finite grid chosen
independently at each scale does not ensure these conditions for a
single chain extending back to $T_0$. Neither the large-jump case nor
repeated square losses have been ruled out. The existing upper-rate
theorem and the [draft paper](../../papers/erdos263/README.md) remain
separate from this research.
