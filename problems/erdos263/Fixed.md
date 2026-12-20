# Erdős 263(i) — fixed rational tails and short CRT blocks

**The unrestricted problem remains open.** A rational counterexample would
have arbitrarily late increases of at least three in its reduced numerator.
If every late increase were at most three, then at late future minima any
two distinct prime factors of the reduced denominator, excluding 3, would
have to be separated by a ratio tending to infinity. These assertions are
proved in Lean. The parity idea behind the first assertion is due to Cook.

## Setup and dependencies

Use [Joint263.necessary](Joint.lean) under the original assumptions
$b_i>0$ and $A_i/b_i\to1$ with $A_i=2^{2^i}$, and suppose the series
is rational. For the tail $T_i=\sum_{j\ge i}1/b_j=u_i/v_i$ in lowest
terms, put $U_i=q L_i T_i$ with $q$ clearing the series denominator
and $L_i$ the LCM of the earlier inputs. Set $M_i=U_i/u_i$,
$f_i=\gcd(L_i,b_i)$ and $r_i=b_iT_{i+1}/T_i$. Then

$$
g_i u_{i+1}=b_i u_i-v_i=r_i u_i,\qquad
g_i v_{i+1}=b_i v_i,\qquad f_i U_{i+1}=r_i U_i.
$$

Here $u_i,U_i$ tend to infinity and $r_i\to1$. A future minimum
of $u$ means $u_j\ge u_m$ for every $j\ge m$. There are arbitrarily
late such minima. Minima of $U$ are defined separately. We use the
[near-doubling theorem](Growth.md) at the latter indices only.
The eventual hypotheses about $b_i$ and $B_i=b_i/A_i$ below follow
from the given limit and $A_i\to\infty$.

## Active primes and the crossing obstruction

[Persistence263.exit](Persistence.lean) gives an arithmetic version of
[Cook, Lemma 7.1 and Corollary 7.2](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf#page=27).
Losing $p^k$ from $v_i$ forces $p^k\mid b_i$ and $p^{k+1}\mid g_i$.
If $p^k$ already divides the prefix LCM at the start of an interval
and disappears during it, the product of $f_i g_i$ on that interval
is divisible by $p^{2k+1}$. In particular, a bound
$g_i u_{i+1}<p^{k+1}$ throughout protects the prime power.

[Support263.active](Support.lean) counts primes **still dividing**
$v_n$. Let $\omega$ count distinct prime factors. For $b_i>1$ from
$N$ onward, with negative exponents truncated at zero, we prove

$$
2^{\max(0,n-N-\omega(v_n))}\le \prod_{i<n} f_i g_i.
$$

Each input coprime to its past contributes a fresh prime from $N$
onward, following the support argument of
[Bado, Theorems 6.1 and 9.1](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243).
Other inputs cost at least two in $f_i$. Since $L_n$ divides
$v_n\prod_{i<n}g_i$, every missing prime must divide the cumulative
cancellation. Finally $u_n U_n\prod_{i<n}f_i g_i$ has successive ratio
$r_n^2\to1$, so for every fixed natural $k$ eventually
$k\max(0,n-\omega(v_n))<n$. This gives the lower bound
$\omega(v_n)\ge n-o(n)$ with no upper bound asserted.

### Excluding jumps bounded by two

[OddCrossing263.frequent](OddCrossing.lean) uses the odd-level
obstruction of [Cook, Section 7.3](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf#page=33)
at a future minimum. Take a late minimum $m$ of $u$ with all subsequent
rates below two. The support bound supplies a prime $p\ge7$ dividing
$v_m$. Set $S=p(2u_m+1)$ and take the first index $n$ reaching or
exceeding $S$. Losing $p$ at an earlier step $j$ would give

$$
p^2 u_m\le g_j u_{j+1}<2S\le p^2 u_m.
$$

Therefore $u_n$ cannot equal $S$ by coprimality. Crossing the odd
level $S$ in a jump of two would give two consecutive even numerators.
But $\gcd(u_i,u_{i+1})=1$ by the numerator equation.
Thus the crossing jump is at least three. In fact it ends above every
height since $m$, without any assumption on earlier heights.

### The remaining bounded-jump cases

[Spacing263.deadline](Spacing.lean) first gives the usual CRT test across
arbitrary intervening cancellations. If upward jumps are at most $K$,
pick $K$ distinct primes in $v_m$ with product $P$. Before first reaching
$u_m+P$, some chosen prime $p$ must disappear, forcing
$p^2 D<2(u_m+P)$ whenever $D$ bounds the subsequent numerators below
and all subsequent rates are less than two.

[ShortBlock263.deadline](ShortBlock.lean) needs only **$K-1$ active
primes** for $K\ge2$. Choose a prime $p_0\mid K$ and distinct
$p_1,\ldots,p_{K-1}$ in $v_m$, all different from $p_0$. Let
$P=\prod_{j<K}p_j$. Find $u_m\le t<u_m+P$ with
$p_j\mid t+j$ for $0\le j<K$ by CRT. If the active primes persist,
the first step above $t$ must skip $t+1,\ldots,t+K-1$.
The only remaining crossing goes from $t$ to $t+K$. Both endpoints
are divisible by $p_0$, violating adjacent coprimality. Thus at a
future minimum some $1\le j<K$ satisfies

$$
p_j^2 u_m < 2(u_m+P).
$$

For $K=3$ take $p_0=3$ and any primes $p<q'$ dividing $v_m$ other
than 3. Then $p^2u_m<2(u_m+3pq')$ and $p^2\ge4$ imply

$$
q' > p u_m/12.
$$

This is [ShortBlock263.three](ShortBlock.lean). For instance, once
$u_m>24$ even two such primes within a factor of two are impossible
under the three-unit cap. The earlier separation result for a two-unit
cap is superseded by the odd crossing.

**Remaining obstruction.** A large number of distinct primes gives
no guarantee of two comparable primes. In the three-unit case their
ordered product would have to be at least
$2^s(u_m/12)^{s(s-1)/2}$ for $s$ eligible primes, by multiplying the
successive lower bounds. Even this paper estimate fits within the
doubly exponential denominator size when $s$ is near $m$ and
$u_m=O(m)$. For larger caps the product test is weaker. With unbounded
jumps the crossing itself can skip the block.

## Dyadic displacement and recovery

At a late future minimum $m$ of $U$, put
$Y_i=B_i U_i/U_m$ and $F_i=f_i U_i/U_m$. The one-step inequality
$r_i B_{i+1}<B_i^2$ implies $Y_{i+1} F_i<Y_i^2$.
Since $F_i\ge1$ and $Y_i\ge1/2$ throughout the future, repeated
squaring forces $Y_i\ge1$. [Weighted263.bound](Weighted.lean) proves
for each $k\ge1$

$$
\prod_{j=0}^{k-1} F_{m+j}^{2^{k-1-j}} < B_m^{2^k}.
$$

The formal product starts at one and squares its previous value
before multiplying by the next factor. It includes every step across
the gaps between near-doubling intervals. At $k=2$ the product
dominates $r_m$, which is at least one. Equality $g_m u_{m+1}=u_m$
would imply $u_m\mid v_m$ despite $u_m>1$. Hence the integer test
[Displacement263.lattice](Displacement.lean) is

$$
A_m^4 (u_m+1)<b_m^4 u_m.
$$

In particular $b_m>A_m$. Factoring the difference of fourth powers
and using $b_m<2A_m$ gives the paper consequence
$15u_m(b_m-A_m)>A_m$. A truncated minimum is insufficient. With
$u=10,v=149,b=A=16$ the first step rises to $11$ without cancellation
while the integer test fails.

[Collapse263.uniform](Collapse.lean) turns the previous paper
argument into a Lean theorem. If upward jumps are eventually bounded
by $K$, then for each $D$ there is a uniform $C$ such that a late
start with $M_m\le D$ has gain at most $C$ up to the first reduced
cancellation. On a constant multiplier stretch the local record
estimate applies with threshold $DK$. While $g=1$, the multiplier
can only decrease and it is a positive integer. Induction on its
upper bound gives the result even with changes in $f$.
Escape forces a first cancellation $i\ge m$ with
$3u_{i+1}\le2(u_m+C)$. Thus $M_m$ tends to infinity along future
minima of $u$ under the cap. This leaves the possibility of large
multipliers and long recovery periods.

## Fixed-seed census

We tested all **3,039,650,754** reduced fractions $0<u/v\le1$ with
$v\le100000$ at initial indices 0 through 4. The smaller run through
10000 contains 30,397,486 fractions. Every seed follows a single
continuation, shared across the scales where still viable.

[Koizumi, Conjecture 1 and Corollary 3](https://math.colgate.edu/~integers/aa28/aa28.pdf)
gives the centered rule and reports a different computation at this
denominator cutoff. Here $x=v/u$, $b=1+\lfloor x+1/2\rfloor$,
$r=b-x\in(1/2,3/2]$, and $x'=x(x+r)/r$. A candidate path needs
$x/A\to1$. We stop at the first applicable certificate in this order.

1. **Unit** means $u=1$. The numerator stays one, contrary to escape.
2. **High** means $2x\ge3A$. Then $2x'>3A^2$.
3. **Low** means $2(x+1)\le A$. Then $2(x'+1)<A^2$.

The two absorbing inequalities are proved in [Displacement.lean](Displacement.lean).
At initial indices at least five, $A\ge2^{32}$ makes every tested seed
low immediately, including any unit case counted separately.

| Initial index | Low | High | Unit | Unresolved | Maximum steps | One longest seed |
|---|---:|---:|---:|---:|---:|---|
| 0 | 662,673,142 | 2,321,837,016 | 55,140,596 | 0 | 20 | 45333/76529 |
| 1 | 2,090,819,822 | 915,497,292 | 33,333,640 | 0 | 17 | 24825/98909 |
| 2 | 2,823,391,164 | 202,716,503 | 13,543,087 | 0 | 15 | 5919/91961 |
| 3 | 3,025,815,259 | 11,688,141 | 2,147,354 | 0 | 12 | 257/81391 |
| 4 | 3,039,544,442 | 0 | 106,312 | 0 | 1 | 3/98312 |

The census is computational evidence. The centered rule need hold
only eventually. A rational sum with a small denominator can have
a much larger reduced tail denominator by the time the rule starts.
The census therefore gives no bound on the denominator of a putative
rational sum. In particular it cannot replace the [fixed-state
criterion](Seed.lean).

[fixed.cpp](fixed.cpp) uses unsigned 64-bit arithmetic while both
$v$ and the enlarged LCM multiplier are below $2^{30}$, then GMP.
On this fast path $b\le v+2$, the new reduced numerator is at most
$v$ and the raw new denominator is below $2^{61}$. The scale shifts
below 64 are at most 32. Larger shifts immediately give the low
certificate. The computation reports pending cases if a surviving
state reaches 20 steps or exceeds the denominator bit budget before
the next transition. The final step's certificates are checked first.

[Saved results](fixed-results) include counts of cancellation, loss
of any old prime power ($v_i\nmid v_{i+1}$), multiplier increases
and strict sign reversals of reduced jumps. This finite multiplier
uses the LCM enlarged by the seed denominator, as in [Growth](Growth.md).
[fixed.py](fixed.py) checks totient counts by denominator class and
replays every reported maximum using Python integers. The tests also
compare all aggregate columns against Python through denominator 128.

## Replay and status

Use the [prepared project](README.md#replay-and-attribution) from this
directory. The route checker covers 161 reports. The eight Python suites
cover 64 tests. Each SMT file gives four contradictions and a satisfiable
control. The full census needs a C++17 compiler and GMP development files.

```sh
src=$PWD
(cd "$OMA_FC" && "$src/../../scripts/capped.sh" timeout 1800 bash "$src/check-routes.sh")
python3 -m unittest test_reduced test_orbit test_global test_routes test_history test_quantitative test_growth test_fixed
for s in orbit global routes budget growth fixed; do z3 "$s.smt2"; done
python3 fixed.py 100000 fixed-results/{1..8}.txt
```

For a fresh run in Bash, keep the generated results in a temporary directory.
The eight shards can also run sequentially.

```sh
set -e
out=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra fixed.cpp -lgmpxx -lgmp -o "$out/fixed"
"$out/fixed" 1 10000 1 > "$out/10000.txt"
for i in {1..8}; do "$out/fixed" "$i" 100000 8 > "$out/$i.txt"; done
python3 fixed.py 100000 "$out"/{1..8}.txt
diff -r fixed-results "$out" --exclude=fixed
```

The December 20 upstream check found a [sibling submission](https://github.com/lefttosolve2/open-math-agents/pull/325362)
and a [merged telescoping bound for Erdős 243](https://github.com/lefttosolve2/open-math-agents/pull/312562).
The latter assumes an eventual denominator inequality that the dyadic
limit alone does not supply. No unrestricted proof was identified in this
check. We make no priority claim for the partial results.
