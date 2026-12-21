# Erdős 263(i) — prime re-entry and the cost of temporary rises

**The unrestricted proof remains open.** We can now rule out a
counterexample with bounded permanent rises and a future minimum that
repeatedly grows at least linearly. If the minimum grows more slowly,
the same accounting forces very large cumulative temporary rises.

## An input-only criterion

Let the positive integers bᵢ satisfy 2^(2^i)/bᵢ → 1. Put Lᵢ equal to
the LCM of the inputs strictly before i, with L₀ = 1, and Wᵢ = Lᵢ/bᵢ.
[FloorGrowth263.irrational](FloorGrowth.lean) proves irrationality
of the reciprocal sum under these two additional conditions.

1. For some fixed real c, every sufficiently late i has a j > i
   with Wⱼ ≤ Wᵢ + c.
2. For some fixed positive integer D, there are arbitrarily large n
   such that **every** j ≥ n satisfies D Wⱼ ≥ n.

The second condition concerns a whole tail. Isolated high peaks do
not suffice. The first permits jumps of any size that later subside.
No restriction on prime reuse is assumed.

## Counting arrivals

Use the [rational orbit](Joint.lean) and [permanent gains](Retained.md).
Write Uᵢ = q Lᵢ ∑_{j≥i} 1/bⱼ, Vᵢ = min_{j≥i} Uⱼ and fᵢ = gcd(Lᵢ,bᵢ).
Then Uᵢ tends to infinity, Uᵢ − qWᵢ tends to zero and
fᵢ Uᵢ₊₁ = rᵢ Uᵢ with rᵢ → 1. The reduced tail uᵢ/vᵢ satisfies
gᵢ uᵢ₊₁ = rᵢ uᵢ.

Fix K ≥ 1 and select K distinct primes larger than K dividing L_N.
[FloorGrowth263.group](FloorGrowth.lean) supplies them from the
sparsity of shared factors and the count of fresh inputs. Let H be
their product, w = H+K and C = H+2K. On [m,n) with m ≥ N define

* aᵢ counts selected primes dividing Uᵢ₊₁ but not Uᵢ, and T = ∑ aᵢ.
* E sums **entire** increments Vᵢ₊₁ − Vᵢ that exceed K.
* R_B sums max(0, Uᵢ₊₁ − Uᵢ − B).

[Frequency263.frequency](Frequency.lean) gives, when Uₙ = Vₙ,

    Uₙ ≤ Uₘ + w + C(E + T + K).

Restart the CRT crossing at the next attained minimum. This reduces the exit
coefficient from (w+1)C to C. Each
exit consumes a prime present initially or one that arrived during
the interval. Telescope separately for each prime to count simultaneous
arrivals. For every sufficiently large integer s take m and n to be
the last indices with U ≤ s and U ≤ 2s respectively. Then m < n,
10s < 11Uₘ, 20s < 11Uₙ and

    s ≤ 4C(E + T).

Thus on each such interval either E ≥ s/(8C) or T ≥ s/(8C).
This alternative needs no cap on permanent gains.

[EntryBudget263.packed](EntryBudget.lean) takes the product Pᵢ of
the arriving primes and proves

    2^aᵢ ≤ Pᵢ,   Pᵢ | fᵢ,   Pᵢ² | gᵢ,   Pᵢ³ | fᵢgᵢ.

At any sufficiently late minimum m, for every n ≥ m and any fixed
positive integer d chosen before m, we have dT ≤ n−m. Indeed
2^T ≤ ∏ fᵢ ≤ ∏ rᵢ and eventually rᵢ^d ≤ 2. Hence if V has increments
eventually bounded by K, each doubling takes more than any prescribed
constant times s, eventually. Taking s = floor((Vₜ−1)/2) puts the
second endpoint strictly before t. This proves Vₜ = o(t). Condition
1 above gives such a K by [transfer](Permanent.lean), while condition
2 and Uᵢ − qWᵢ → 0 preclude sublinear V.

**Unbounded increments.** [FloorGrowth263.mass](FloorGrowth.lean)
uses the same choice of s. For every fixed K, group and positive D,
at all sufficiently large t with t ≤ D Vₜ,

    t ≤ 32 D C E[0,t).

So a repeatedly high floor requires substantial permanent growth above
every fixed cutoff. The constant depends on the prime product. This
does not force any individual increment to be comparable to Vₜ.

## Quadratic upward movement

For each fixed B there is a constant P from the [record bound](Records.lean).
[Excursion263.restart](Excursion.lean) proves at any sufficiently late
minimum m, for every n ≥ m,

    Uₘ T + 4 Uₙ ≤ 4(Uₘ + P + B + P R_B).

At an arrival, rᵢ < 4/3 and fᵢ ≥ 2^aᵢ imply
4(Uᵢ−Uᵢ₊₁) ≥ 2 Uₘ aᵢ. Split at the final arrival and apply the record
bound to the remaining stretch. One Uₘ aᵢ covers the restart overhead
4(P+B), leaving the other for the count. Induction covers all earlier
arrivals. If V has increments eventually bounded by K, then on every
sufficiently late doubling interval [Excursion263.quadratic](Excursion.lean)
gives

    s² ≤ 32 C P R_B.

This measures total upward movement above a cutoff. It gives no
quadratic lower bound on a single peak or on the number of steps.

## Testing recursive use of the bound

[frequency.py](frequency.py) separates exact reduced windows from an
artificial sequence satisfying just the loss identities. At level s,
start at U = s. Use a squarefree product R containing 2. Admit each
next prime p when s first reaches (Rp)^4+1, with R evaluated before
admission. Since s is then 1 modulo p, M = gcd(U,R) stays unchanged
at admission. Every fixed prime eventually participates.

Let E and X here denote the products of primes entering and leaving
between s and s+1. Set f = EX, g = E². Climb in the residue class
s modulo R up to the largest such integer ≤ f(s+1), using steps
R floor(√s) and merging a short final remainder. Use f=g=1 on the
climb, then take the designated loss step to s+1. With u=U/M,

    M' f = M g,    r = f U'/U = g u'/u → 1.

Indeed R ≤ s^(1/4) eventually, and the final rounding error is below R.
The global floor rises by one per stage. On the interval ending at the
peak the local floor follows every large step. Thus a global bound on
permanent rises cannot simply be reused inside each climb.

The model fails an exact arithmetic test already at s=1600. Its first
clean step goes from 1600 to 1840 with M=2. The reduced numerators
800 and 920 have gcd 40. In a true orbit bᵢuᵢ−vᵢ = gᵢuᵢ₊₁ forces
consecutive reduced numerators to be coprime. The construction only
tests the counting argument. The next target is to bound the lengths
of climbs compatible with this coprimality **and** the same propagated
denominator across successive losses. Finite clean CRT windows alone
allow large gains, as in the [earlier controls](Retained.md).

## Replay and related work

Run `python3 frequency.py` and the [complete checks](Mass.md) here.
The [tests](test_frequency.py) cover nested minima, telescoping,
simultaneous arrivals, prime admission, clean windows and the five
saved extremal seeds. For each reduced seed 1 ≤ u ≤ v ≤ 256 and each
offset 0 through 4, use the [fixed stopping rules](fixed.py), initial
L=v and q=1. The 31,922 nonempty windows give 60,711 steps. Among
2,3,5,7,11,13 dividing the initial v there are 5,515 arrivals,
1,259 exits and 13 steps with multiple arrivals. In 60 windows the
arrival count exceeds the size of that initial group. All observed
minima truncate at the window endpoint. No start-6 enumeration was used.

The [merged 263 reduction](https://github.com/lefttosolve2/open-math-agents/pull/316094)
and [closed bounded-visits proposal](https://github.com/lefttosolve2/open-math-agents/pull/325362)
leave this case unresolved. The [243 telescoping argument](https://github.com/lefttosolve2/open-math-agents/pull/312562)
and [Cook's CRT method](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf)
motivate the local accounting. [Hough](https://arxiv.org/abs/1307.0874)
controls distinct congruences covering all integers. Here the CRT
blocks are finite and their spacing matters. [Darsana and Rout](https://arxiv.org/abs/2602.06667)
treat parametric linear recurrences specialized at roots of unity.
The denominator update here depends on the changing input and gcd.
[Koizumi](https://arxiv.org/abs/2504.05933) gives useful reciprocal-sum
uniqueness results, but this argument still needs a bound on a single
rational orbit. No priority claim is intended.
