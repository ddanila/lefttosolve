# Three routes to Erdős 263(i)

Write Aᵢ = 2^(2^i). We assume positive integer inputs with Aᵢ/bᵢ → 1.
The unrestricted irrationality assertion remains open here.

## Can the limit force the polynomial criterion?

**Eliminated for this criterion.** [Avoidance.lean](Avoidance.lean)
constructs one sequence that eventually avoids the threshold in
[PolynomialGap.lean](PolynomialGap.lean) for each fixed degree d and
exponent k. The modulus M may be any divisor of the preceding product P.
The polynomials f and q may vary with the index. Whenever
bᵢ₊₁ + q(bᵢ) ≡ f(bᵢ) modulo M, their combined coefficient weight plus
one, W, satisfies M^k < W^k 2^i eventually.

Start with fourteen ones. Alternate powers of two and three, choosing cᵢ
as the first power strictly above i. Take a to be the greatest positive
integer congruent to 1 modulo 6 with aP ≤ (Aᵢ−7)cᵢ. Round aP/cᵢ up
by choosing bᵢ = 6(floor(aP/(6cᵢ))+1)+1. The invariant P ≤ Aᵢ
makes this possible. The rounding gives bᵢ ≤ Aᵢ and
i(Aᵢ−bᵢ) ≤ 13Aᵢ, enough for the limit.

Now bᵢcᵢ = aP + rᵢ where rᵢ ≤ 7cᵢ and gcd(rᵢ,cᵢ) = 1.
Adjacent denominators are coprime. Both successive identities reduce
modulo M, so PolynomialGap263.bound gives M ≤ W(42i)^(d+1).
Every fixed power of 42i is eventually below 2^i. This rules out
deducing the required large congruences from asymptotics alone.
The construction makes no claim of a rational sum.

## Can overlapping reconstructions contradict each other?

**Blocked at compatibility.** [WindowGlue.lean](WindowGlue.lean)
shows that for Dᵢ = bᵢXᵢ − Xᵢ₊₁, each valid edge forces
Dᵢ > 0 and Dᵢ₊₁ = bᵢDᵢ. Consequently every later edge already
satisfies bⱼXⱼ ≡ Xⱼ₊₁ modulo Dᵢ. These tests add no exclusions
once the edge equations hold.

For an actual orbit write H[a,c] for the gcd of reduced denominators
on that interval. For a ≤ j ≤ c ≤ d the gcd of H[a,c] and H[j,d]
equals H[a,d]. By WindowGlue263.shared this exceeds every fixed
power of the local size throughout the union for all sufficiently late
a with d−a ≤ K 2^a, for each fixed K. Thus even a large shared
modulus is consistent with the orbit equations. Trace rigidity gives
uniqueness when its hypotheses hold. A contradiction would require
an independent restriction on which traces can occur.

## How many seeds must be excluded?

**Advanced to an equivalence.** Let C(n,d,L,k) count distinct starting
triples (bₙ,Xₙ,Xₙ₊₁) that extend through k edges of a
[Frontier window](Frontier.lean) and satisfy

    (d+1)|Aᵢ−bᵢ| < bᵢ     for n+L ≤ i ≤ n+k.

[FiniteTarget263.target](FiniteTarget.lean) proves that unrestricted
irrationality is equivalent to

    ∀ N, ∃ n ≥ N, ∃ d, ∀ L, ∀ sufficiently large k, C(n,d,L,k) = 0.

A seed surviving all lengths determines a single infinite path by
agreement on common prefixes. If it misses the limit, some fixed
accuracy fails arbitrarily late. There are finitely many starting
triples, so take one d large enough for all such paths, then for
each delay L take a common cutoff over all failures and finite deaths.
Conversely a convergent infinite path passes any fixed accuracy after
some delay. The order of d and L matters. No rate of convergence is
assumed.

[decisive.py](decisive.py) counts by grouping proportional initial
pairs and recording an arithmetic progression for each branch.
Scaling the pair scales every forced observation. For n ≥ 3 the
bound 2Xᵢ₊₁ < bᵢ follows from the initial cap and subsequent growth
by at most 9/8 while Aᵢ squares.

For consecutive heights x,y put p = y/gcd(x,y). Split each progression
by the index modulo p. On each child the current input is constant
modulo p, so the next height t ≡ −xb² modulo y is unique in the band
if it exists. To see the induction, changing the starting index by
p times h changes the current input by a multiple of ph. Subtracting
the two next-input formulas (xb²+t)/y − b then gives a multiple of h.
This restores the same invariant for the child. Inverting each increasing
quadratic with integer square roots clips the progression to the next
allowed interval. The Python count is separate from the Lean proof.

| Start and filter | Counts beginning at zero edges |
|---|---|
| 3, coarse | 65, 0 |
| 4, coarse | 294930, 36519, 4683, 715, 92, 29, 3, 1, 0 |
| 4, d=31 and L=2 | 294930, 36519, 1163, 30, 0 |
| 5, coarse | 104152957025, 12505123046, 1271157247, 143965345, 17296814, 4429114 |

Reproduce with `python3 -c 'from decisive import count; print(count(5,5))'`.
The tests compare both coarse and delayed counts at start 4 with direct
enumeration. See [Mass.md](Mass.md) for the full check commands.

For each surviving branch of stride S, [Expansion263.width](Expansion.lean)
bounds its size by 1 + floor(Aₙ/(4S(3/2)^k)). The additive one persists
even after the interval is shorter than the stride. At start 4 the last
seed survives from depth six to seven. A uniform proof must account for
singletons. The next target is to force recurring deviations on any
infinite singleton continuation, with the accuracy allowed to depend
on the start. Counting average losses alone does not establish this.
