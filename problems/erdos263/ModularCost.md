# Minimum cancellation costs for Erdős 263(i)

For positive integer inputs $b_i$ assume $A_i/b_i\to1$ with $A_i=2^{2^i}$.
If $\sum_i1/b_i$ is rational, the reduced tails $u_i/v_i$ satisfy

$$b_i u_i=v_i+g_i u_{i+1},\qquad b_i v_i=g_i v_{i+1},\qquad
G_N=\prod_{i<N}g_i=2^{o(N)}.$$

The [signed decoder](GapDecode.md) eventually recovers both coordinates.
The strongest new recovery statement needs only three consecutive
heights and two inputs. **Every sufficiently late minimum-cost path
modulo the first input has the correct second cancellation**, even
when neither endpoint nor the interior denominator is supplied.
The unrestricted problem remains open.

## What the minimum measures

[ModularCost](ModularCost.lean) fixes $M>0$ and a window $[m,n]$.
Allow any denominator residues $z_i$ and positive costs $f_i$ satisfying

$$b_i u_i\equiv z_i+f_i u_{i+1},\qquad
b_i z_i\equiv f_i z_{i+1}\pmod M,\qquad \gcd(u_i,z_i,M)=1.$$

The gcd condition includes the last state. At any chosen indices pin
$z_i$ to the observed denominator modulo $M$. The cost $C$ is the
minimum product of the $f_i$ over steps $m\le i<n$. Each factor can be
replaced by its positive representative in $[1,M]$. A common modulus
enforces a single choice of factor across all its prime powers.
Lean uses zero for infeasibility. Python returns `None` if no solution
exists within the optional cap. On a rational orbit every late test
has a witness.

For any family of windows ending by $N$ with maximum step multiplicity
at most $W\ge1$, even with different moduli and pins,

$$\prod_j C_j\le G_N^W,\qquad (\prod_j C_j)^k<2^{NW}$$

for every fixed positive $k$ eventually. The first inequality uses
the actual orbit as a witness on each window and interchanges products.
The second gives an input-only irrationality test if violations occur
arbitrarily far out. The [earlier overlap bound](SkipWindows.md)
also applies when one only knows a failed cancellation-free pattern.

### Two modes of recovery

With all states pinned, subtracting the equations for two choices
forces $M$ to divide their difference times both $u_{i+1}$ and
$v_{i+1}$. These coordinates are coprime. The minimum uses the
positive representative of $g_i$ modulo $M$, including $M$ for zero.
[PinnedCost](PinnedCost.lean) verifies exact recovery when $g_i\le M$.
Consequently optimizing fully pinned costs alone cannot supply an
independent reason why cancellation must grow.

[HiddenCost](HiddenCost.lean) instead takes $M\mid b_i$ and no pins.
Write $t=b_{i+1}u_{i+1}$ and $w=u_{i+2}$. Any two-step path with
costs $a,c$ has $a t\equiv acw\pmod M$. If another pair $d,e$
satisfies this congruence and $(acw)(dew)<M$, cross multiplication
gives $adcw=adew$ over the integers. Thus $c=e$. In particular
if $(g_i g_{i+1} w)^2<M$, every path costing at most the true
product has second factor $g_{i+1}$. This includes every minimizer.
For $M=b_i$ the size condition holds eventually because
$(G_{i+2}u_{i+2})^2<2^{i+1}<b_i$. Hence

$$g_{i+1}\le C_{[i,i+2]}\le g_i g_{i+1}.$$

Multiplying these inequalities shows that the logarithms of the
overlapping two-step costs track cumulative log cancellation within
a factor of two, apart from endpoints. This explains the missing
lower bound. It would have to force large costs on the linked inputs,
even after their true denominators have been hidden.

## Counting and modular patterns

[AdaptiveSieve](AdaptiveSieve.lean) combines the prefix witnesses of
[InputGap](InputGap.lean) with the nonunit fibre bound of
[PairSieve](PairSieve.lean). Fix $k\ge1$. Eventually for every
$M\mid\prod_{j<i}b_j$, $M>0$, and $T^k\ge2^i$, an admissible
$b_i\bmod M$ must have $x b_i\equiv y$ with $1\le x\le T$ and
$1\le y\le 2T$. For fixed $x$, $d=\gcd(x,M)$ restricts $y$ to
multiples of $d$, each having $d$ preimages. Thus at most $2T^2$
residues survive, even when $x$ is a nonunit.

As a counting consequence, take $M=b_{i-1}$ and pick any interval
of $H$ consecutive candidate inputs. There are at most
$2T^2\lceil H/M\rceil$ survivors. For $H\ge2^{\eta i}$, fixed
$\eta>0$, choosing $k>2/\eta$ and $T=\lceil2^{i/k}\rceil$
makes the surviving fraction exponentially small. This is a count of
choices given a prefix. It does not exclude one exceptional continuation.

[ModularBlocks](ModularBlocks.lean) shows that a fixed length $L$
cannot contain a failed reset in **every** sliding window starting in
$[N,2N)$ for arbitrarily large $N$. The prime and phase can vary by
window. There are $N$ windows, overlap at most $L$ and horizon $3N$
when $N\ge L$. The earlier sparsity bound with $k=3L$ gives a
contradiction. In particular any eventually periodic residue profile
of period $p$ starting at a zero must admit the cyclic walk modulo $p$.

[ModularShadow](ModularShadow.lean) applies that result to eventual
agreement modulo a single prime with a function of the index. If two
adjacent function values vanish, the first numerator equation forces a
zero denominator at a zero height. For $a x^2+r x+c$, this happens
at $t=-(a+r)/(2a)$ whenever $2a\ne0$ and $a^2+4ac-r^2=0$ in the
field. For $a x^3+r x$ it happens at zero if $a+r=0$. These conditions
apply to modular agreement alone, including nonmonic profiles.

## A limitation of fixed moduli

The following construction is on paper. Lean proves the local
blindness lemma and the adaptive rejection inequality. The construction
does not satisfy the exact denominator recurrence.

Start at index 2. In phase $k=1,2,\ldots$ let $M=k!$ and list

$$u_i=1+M(k^2+j),\qquad 0\le j<(k+1)^3-k^2.$$

The next height is always $x=u_i+M$, including at the phase boundary.
Consecutive heights are coprime, the ratios tend to one and jumps
are unbounded. The start of phase $k$ has order $k^4$, so
$\log u_i=o(i)$. Both heights are eventually 1 modulo each fixed
integer. Choose the unique $3i\le\delta_i<3i+Mx$ such that
$b_i=A_i+\delta_i\equiv1\pmod{Mx}$. Set $v_i=b_i u_i-x$ and $g_i=1$.
Then $b_i/A_i\to1$, the numerator equation is exact,
$\gcd(u_i,v_i)=\gcd(x,b_i v_i)=1$ and $M\mid v_i$.
Every fixed modulus eventually divides every proposed denominator.
All late windows have cost one even with every state pinned.

But $b_i\equiv r=\delta_{i-1}^2+\delta_i\pmod{b_{i-1}}$.
Eventually $ix<ru_i$ and $i r u_i<b_{i-1}$ since $x\le2u_i$ and
all factors on the left grow subexponentially. In particular
$b_{i-1}\nmid v_i$. By `AdaptiveSieve263.costly`, no path modulo
$b_{i-1}$ on steps $i-1,i$ has product at most $i$. The small congruence
would require $aru_i=acx$ with $ac\le i$, which is impossible.
The proposed heights and denominators are not asserted to be the
decoder outputs of these inputs. This construction only tests the local restrictions.
It does not give a rational example.

## Computation

[The solver](modular_cost.py) eliminates $z_i=b_i u_i-f_i u_{i+1}$
modulo $M$. A successor cost lies in a linear congruence class.
Generalized CRT includes any pins. A priority queue enumerates these
classes lazily in increasing product order and merges equal step and
factor states. With a free terminal state the final equation fixes
$z_n$ modulo $M/\gcd(f_{n-1},M)$ when solvable. Check coprimality
there and choose a unit lift at the remaining primes. Weighted interval
scheduling maximizes the product over disjoint step ranges.
[Independent tests](test_modular_cost.py) enumerate both coordinates
and multipliers on small moduli, including prime powers.

The [replay commands](Mass.md) test 31,922 primary seed windows with
60,711 steps. Six alternative scales are separate. The primary replay
uses $M=30030$ and no cost cutoff. Pins come from exact seed states.
Restarts have no presumed earlier history.

| Measurement | Count |
| --- | ---: |
| Intervals | 109,691 |
| Exact recovery with all states pinned | 109,691 |
| Exact recovery with no pins | 83,534 |
| No-pin minimum above one | 42,920 |
| Intervals improved by pinning just the entering state | 26,157 |
| Steps improved over the maximum of six independent prime prices | 3,144 |
| Windows with exact recovery by disjoint no-pin packing | 26,752 |
| Two-step windows satisfying the adaptive size condition | 1,141 |

All 60,711 pinned steps were exact already, so lifting to include
8, 9 and 25 gave no further gain. A synthetic cancellation of 65,536
tests strict improvement. Among the 1,141 pairs with room, 1,112
had product at most 64 and were also checked by exhaustive comparison.
The replay also computes costs at lengths $m,m^2,2^m$ and first recovery
after drops. The fixed-modulus control uses 8,000 symbolic steps and
11 explicit inputs at the actual scale.

The cyclic solver rejects all 2,646 profiles $a x^d+r x+c$ tested
with $-10\le r,c\le10$ and $(a,d)$ in
$(2,2),(3,2),(4,2),(1,3),(2,3),(1,4)$, using primes through 97.
These counts give no theorem about higher-degree profiles in general.

## Upstream and literature check, 22 December 2026

* [The upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/302649)
  and [the merged bounded-visits proof](https://github.com/lefttosolve2/open-math-agents/pull/316094)
  isolate the branch where the prefix LCM divided by $A_i$ tends to
  infinity. This gives many potential moduli. It supplies no distribution
  law for the next input conditional on that prefix.
* [The related Erdős 243 proof](https://github.com/lefttosolve2/open-math-agents/pull/312562)
  telescopes when $b_{i+1}\ge b_i(b_i-1)+1$ throughout the tail.
  The original limit permits either sign. [The sign analysis](Loss.md)
  already excludes relying on that eventual inequality here.
* [Koizumi's pseudo-greedy results](https://arxiv.org/abs/2504.05933)
  motivate integer recovery and explain why an almost-everywhere
  argument leaves the prescribed base 2 unresolved. The counting
  argument above is conditional on the prefix and gives no independence.
* [Heath-Brown's finite-field iteration bounds](https://arxiv.org/abs/1701.02707)
  concern repeated iteration of a fixed quadratic. Eliminating the
  input on a clean step here gives $z\mapsto z(z+u_{i+1})/u_i$
  when $u_i$ is invertible. This map can change at every step and
  a zero introduces a reset. The periodic test instead analyzes the
  entire word. For comparison, with the input free and all heights
  nonzero modulo $p$, the all-zero denominator path always works.
  Thus at least $(p-1)^{L+1}$ of the $p^{L+1}$ length-$L$ step words
  survive the height-only test.
* [Polynomial values and the larger sieve](https://arxiv.org/abs/1409.7160)
  studies a common set occupying few residue classes across many
  primes. Here different indices have different allowed sets.
  Even for one index, the prefix may lack many moderate prime
  divisors. The composite-modulus count avoids that hypothesis.

The next missing statement is a deterministic constraint on successive
choices from these small sets. A useful target would be to force,
on arbitrarily late doubling intervals, a positive density of pairs
with no product-one solution using the preceding input as modulus.
Alternatively a smaller number of windows could suffice if their
combined log cost is linear after accounting for overlap.
