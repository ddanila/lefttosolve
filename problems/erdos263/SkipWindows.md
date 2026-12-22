# Unbounded jumps and modular paths in Erdős 263(i)

Assume positive integers $b_i$ with $A_i/b_i\to1$ for $A_i=2^{2^i}$.
If $\sum_{i\ge0}1/b_i$ is rational, write the tail starting at $i$
in lowest terms as $u_i/v_i$, with
$b_i u_i=v_i+g_i u_{i+1}$ and $b_i v_i=g_i v_{i+1}$.
Set $G_N=\prod_{i<N}g_i$. We use $g_i u_{i+1}/u_i\to1$,
$u_i\to\infty$ and $G_N^k<2^N$ eventually for every fixed $k$.
The [signed decoder](GapDecode.md) computes $u_i,v_i$ from the inputs
for every sufficiently late $i$. All the irrationality criteria below
use these computed values. The unrestricted problem remains open.

The strongest family exclusion is [the monic quadratic theorem](#all-monic-quadratics).
It applies to exact eventual equality of the decoded heights, with
no assumption on the signs or sizes of earlier jumps.

## Counting skipped intervals

Take $K$ distinct primes common to every denominator on $[m,n]$ and
let $R$ be their product. By the Chinese remainder theorem, a block of
$K$ consecutive forbidden heights recurs every $R$ units.
Write $e_j=\max(0,u_{j+1}-u_j-K)$. Then

$$u_n-u_m < R\left(1+\sum_{j=m}^{n-1}\left\lceil e_j/R\right\rceil\right).$$

[HistoryWindow263.tight](HistoryWindow.lean) moves the barrier by the least
number of periods covering each excess. A step crossing $s>0$ blocks
has length at least $K+1+(s-1)R$. Drops need no charge. The old
[history bound](HistoryRuns.md) replaced each ceiling by $e_j$.
For the allowed odd heights $1\to 1+2s$ with $R=2,K=1$ the new
count $s$ is exact, versus $2s-1$ previously. The selected primes and
$K$ can change between windows. Minimizing $R$ alone need not minimize
the rounded expression.

When the primes divide only the **entering** denominator, failure of
the bound forces one of them to divide

$$H(m,n)=\gcd\left(v_m,\prod_{j=m}^n u_j\right).$$

Indeed if none did, the forbidden blocks would still apply to every
height. This detects a loss even when the prime returns by the end.

## Sharing the cancellation cost

For any finite indexed family of windows $[l_j,r_j]\subseteq[0,N]$ let
$W\ge1$ bound the number of half-open step ranges $[l_j,r_j)$
containing any single step. [SkipCost](SkipCost.lean) proves

$$\left(\prod_j H(l_j,r_j)\right)^2\mid G_N^W.$$

The [aggregate lemma](Aggregate.md) charges each squared encounter
to the cancellation product within its window. Interchanging products
gives the exact exponent at each step. This works with repeated
windows, shared endpoints and windows chosen after seeing the path.

A separate test uses any prime $p$. Set $a_i=u_i\bmod p$ and ask
whether there exist residues $z_i,c_i$ on the tested steps with

$$c_i a_i=z_i+a_{i+1},\qquad c_i z_i=z_{i+1},\qquad
a_i=0\Longrightarrow z_i\ne0.$$

A failed test forces the window's cancellation product to be at least
two. Otherwise the actual denominator and input residues solve every
equation. [SkipWindows](SkipWindows.lean) allows either this charge
or $H^2$ on each window, taking the larger when both apply. For every
fixed $k\ge1$ and all sufficiently large $N$, uniformly over families,
their charges $C_j$ satisfy

$$\left(\prod_j C_j\right)^k<2^{NW}.$$

In particular a family of $s$ failed modular tests has $ks<NW$.
This rules out positive density of failures at bounded overlap. The
prime can vary between tests. Both the encounter and failed-path
criteria apply to decoded windows starting arbitrarily late, so early
decoder errors cannot trigger them.

## Polynomial and irregular profiles

[ModularReturn](ModularReturn.lean) excludes a decoded sequence that
eventually satisfies $2u_i\le3u_{i+1}$ and hits multiples of every
sufficiently large prime arbitrarily late. Indeed $g_i\ge2$ would
give rate at least $4/3$, so cancellation eventually ceases. Thus
$v_m\mid v_n$ whenever $n\ge m$ late enough. The existing
[support theorem](Support.lean) gives arbitrarily large prime divisors
of these denominators, and a later hit violates coprimality.

An eventually exact integer polynomial $P(i)$ escaping to infinity
is eventually nondecreasing, by induction on vanishing finite
differences. A root modulo $p$ gives hits in a whole residue class.
This excludes every polynomial with roots modulo all sufficiently
large primes, including one with any integer root and hence all
$(i+a)^d$ for integer $a$ and positive $d$. No polynomial approximation
of unspecified accuracy is assumed to imply equality.

[ResiduePath](ResiduePath.lean) also tests individual primes. Start a
period at a root. The first equation forces $z_0=-a_1\ne0$, and the
same reset one period later forces $z_p=z_0$. This gives a finite
cyclic test. Lean excludes two explicit profiles.

* $P(i)=i^2+i+1$ fails modulo 3. The word $0,1,1,0$ requires a square
  equal to $-1$.
* $P(i)=i^2+i-1$ fails modulo 11. Starting at $i=4$ the word is
  $8,7,8,0,5$. For nonzero $a_i$ the next residue is
  $z_i(z_i+a_{i+1})/a_i$. From all eleven possible starting residues
  the first three steps give only $0,2,7,8,10$ at the zero, where
  the next step requires $6$. The last triple alone allows
  $8c^2+5=0$.

## All monic quadratics

[MonicHeight263.irrational](MonicHeight.lean) proves irrationality whenever
the decoded height eventually equals $i^2+ai+c$ for any integers
$a,c$. No bound on either coefficient is needed.

Consecutive numerators are coprime by the numerator equation and
reducedness. If a prime divided two consecutive polynomial values at
**any** integer argument, shifting that argument by multiples of the
prime would reproduce the violation arbitrarily late. Translate the
variable by an integer to reduce the linear coefficient to 0 or 1.

* For $x^2+d$ evaluate at $2d$ and $2d+1$. The values are
  $d(4d+1)$ and $(d+1)(4d+1)$. Thus $|4d+1|=1$, forcing $d=0$.
  An integer root rules out this case.
* For $x^2+x+d$ evaluate at $-1$ and 0. Both values are $d$, so
  $|d|=1$. The modulo 3 and modulo 11 exclusions finish the proof
  because translating the variable just shifts the starting phase.

## Replay

Run [skip_cost.py](skip_cost.py) using the [regression commands](Mass.md).
The scan uses all 31,922 primary seed windows, including 18,626
restarts. The six alternative scales are separate controls.

| Check | Count |
| --- | ---: |
| Nonempty intervals | 109,691 |
| Crossing bounds using persistent coprime divisors | 48,393 |
| Strict improvements over the old cost | 10,615 |
| Counts matching the actual number of upward crossings | 45,940 |
| Checks with multiple crossings | 7,857 |
| Further improvements by changing the subset at fixed cap | 19 |
| Intervals with no clean path at one of 2, 3, 5, 7, 11 | 12,764 |
| Of those, intervals with encounter gcd one | 10,616 |

The crossing count uses the smallest residual divisors for each
available cap, then tries all subsets separately when there are at
most eight divisors. No entering-divisor crossing violation was seen
in these short traces. The tests include a reduced two-step example
where a lost factor of two permits both unit steps and costs four.

The overlap replay includes 19,062 intervals of length $m$, 15,572
of length $m^2$, 8,843 of length $2^m$ (positive start $m$) and 576
intervals ending at first recovery after a drop. It checks the exact
per-step multiplicity and the upper bound by maximum depth. These
families can intersect. Finite counts give no asymptotic frequencies.

The cyclic scan rejected all 402 normalized monic quadratics with
$-100\le d\le100$ using primes through 97. This motivated the
coefficient-independent proof above. The finite computation is
independent of the Lean proof.

## Why crossing estimates alone fall short

Here is a paper construction testing the reach of the inequalities.
Take $u_i=P(i+1)$ for $P(x)=x^2+x-1$, $g_i=1$ and $v_0=1$.
Choose $b_i$ to be the largest prime congruent to 2 modulo 5 at most
$T_i=A_{i+1}u_{i+1}/v_i$, and set $v_{i+1}=b_i v_i$.
Inductively $v_i\le A_i u_i$, so $T_i\ge A_i$ and 2 is available.
The [prime number theorem in arithmetic progressions, Theorem 2.1](https://academic.csuohio.edu/soprunov-ivan/wp-content/uploads/sites/93/2023/02/primes.pdf)
gives $b_i/T_i\to1$ by comparing prime counts at $T_i$ and
$(1-\epsilon)T_i$. Hence $v_i/(A_i u_i)\to1$ and $b_i/A_i\to1$.
The inputs are eventually strictly increasing and fresh.

No chosen prime divides any height. For odd primes in this class
the discriminant 5 is a nonsquare by quadratic reciprocity, and
$P$ is always odd. Thus every crossing estimate holds and every
encounter costs one. Consecutive heights are coprime since their
difference is $2x+2$ and $P(-1)=-1$. Even the single-triple
square test holds at every interior height since
$P(x-1)P(x+1)\equiv-4\pmod{P(x)}$.
The heights escape with ratio tending to one and subexponential growth.

These data deliberately omit the numerator equation. The five-value
test above proves it cannot hold throughout any late period. In
particular these proposed heights are **not** asserted to be the
decoded heights of the constructed inputs. This example separates
the tests and gives no counterexample to irrationality.

The missing step is forcing many incompatible modular paths or
expensive encounters on every possible orbit. Sparse interruptions
and paths that satisfy the modular tests still leave the global
inequality consistent with subexponential growth.
