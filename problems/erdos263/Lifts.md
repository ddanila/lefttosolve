# Erdős 263(i) — detecting returns and reconstructing denominators

**The unrestricted proof remains open.** Three results narrow the search.
Prime returns are visible from partial sums. A prescribed reduced path
admits at most one history for a given terminal denominator. Competing
starting denominators separate at nearly the rate of doubling. The last
two facts allow a single compatible infinite path.

## Tests using just the inputs

Assume positive integers bᵢ with 2^(2^i)/bᵢ → 1. Put Lᵢ = lcm of bⱼ
for j < i, Wᵢ = Lᵢ/bᵢ and fᵢ = gcd(Lᵢ,bᵢ). Write

    Sᵢ = ∑_{j<i} Lᵢ/bⱼ,    Gᵢ = gcd(Sᵢ,Lᵢ),    Dᵢ = Lᵢ/Gᵢ.

Start at L₀ = 1, S₀ = 0. Dᵢ is the reduced denominator of the partial
sum. The following are sufficient for irrationality.

* **Small partial denominators.** For some fixed positive integer d,
  Dᵢ ≤ d bᵢ infinitely often. [PrefixReturn263.obstruction](PrefixReturn.lean)
  uses the equivalent Wᵢ ≤ d Gᵢ. This test needs no bound on
  permanent growth.
* **Sparse returns.** Assume some real c satisfies the condition that
  every sufficiently late i has a j > i with Wⱼ ≤ Wᵢ+c.
  For every positive integer K and every cutoff choose K distinct
  primes exceeding both K and the cutoff, each occurring in an input.
  Put C equal to their product plus 2K. Let T(n) count transitions
  p ∤ Sᵢ, p | Sᵢ₊₁ over i < n, summed over these primes. It suffices that
  each such choice can be made with 12 C T(n) < Wₙ eventually.
  [ReturnGraph263.sparseReturns](ReturnGraph.lean) permits infinitely
  many returns. [PrefixReturn263.irrational](PrefixReturn.lean)
  treats eventual absence of returns directly.

To see the mechanism, assume a rational sum and take the
[joint orbit](Joint.lean). Write uᵢ/vᵢ for the reduced tail,
Uᵢ = q Lᵢ uᵢ/vᵢ for its scaled integer height and Mᵢ = Uᵢ/uᵢ.
Then

    Uᵢ + q Sᵢ = Lᵢ U₀,      Mᵢ vᵢ = q Lᵢ.

Consequently Gᵢ divides Mᵢ. Since uᵢ tends to infinity and
Uᵢ − qWᵢ tends to zero, Gᵢ = o(Wᵢ). Also for every divisor of Lᵢ
coprime to q, divisibility of Uᵢ and Sᵢ agrees. This includes prime
powers. Past the first occurrence of every selected prime larger
than q, T counts precisely the [arrivals](Frequency.md) on any later
interval. The earlier floor argument supplies K. Fix any t after all selected
primes occur. For every sufficiently large s depending on t, there
is an interval [m,n) with m ≥ t and

    s ≤ 4 C (T(n)−T(m)),      Wₙ ≤ 2s+1.

Choose t after the sparse bound takes effect. For s ≥ 1 these
inequalities contradict that bound.

To compute the transitions put a = Lᵢ/fᵢ and d = bᵢ/fᵢ. Then

    Sᵢ₊₁ = d Sᵢ + a,      gcd(a,d) = 1.

A prime dividing a keeps its status. A prime dividing d is absent
afterward. When both are units, entry requires the particular nonzero
residue −a/d and a zero must exit. At 2 a match always toggles parity.
For example after the single input 3, either 3 or 6 matches the old
exponent of 3. Appending 3 gives S₂ = 2 and appending 6 gives S₂ = 3.
Only the latter enters. Thus counting matches can overestimate
the returns relevant to the growth argument.

## Reconstruction and separation

[HeightGCD.lean](HeightGCD.lean) recovers the multiplier and constrains
successive triples and quadruples of scaled heights. Write Fᵢ for
gcd(Uᵢ,fᵢ Uᵢ₊₁). The exact identities include

    Fᵢ = Mᵢ = gcd(Uᵢ,qLᵢ),     gcd(Uᵢ,Uᵢ₊₁) = gcd(Fᵢ,Fᵢ₊₁),
    Fᵢ₊₁ fᵢ = Fᵢ gᵢ,          Fᵢ₊₂ fᵢ₊₁ fᵢ = Fᵢ gᵢ gᵢ₊₁.

Here gᵢ is the true reduced cancellation. For one step write u,x for
the two numerators, v,w for the two denominators and b,g for the
input and cancellation. The equations bu = v+gx and bv = gw give

    v² + gxv = guw,      (2v+gx)² = (gx)² + 4guw.

[DenominatorLift263.inverse](DenominatorLift.lean) gives an exact
test for the two equations with u positive. The square root r must
exceed gx and 2u must divide r+gx. Then b = (r+gx)/(2u) and
v = bu−gx. Check positivity and reducedness when using this in a
search. The Lean window theorem propagates uniqueness backward through
arbitrary losses with the same u and g data and terminal denominator.

For a competing lift with denominators y,z put E = y/v−1 and
δ = gx/(v+gx). [LiftGap263.difference](LiftGap.lean) proves

    z/w−1 = (2−δ)E + (y−v)² / (v(v+gx)).

On a genuine orbit δ = rate/b. The rates tend to one and the
reciprocals are summable. [LiftGap263.sharp](LiftGap.lean) proves
that for each ε > 0, every sufficiently late start m, every k ≥ 0
and every competing lift with yₘ ≥ vₘ on the same reduced data,

    yₘ₊ₖ/vₘ₊ₖ − 1 ≥ (1−ε) 2^k (yₘ/vₘ − 1).

Thus if yₘ₊ₖ < 2vₘ₊ₖ and the distinct starting denominators agree
modulo H, necessarily (1−ε) 2^k H < vₘ. This last consequence is
on paper. It complements [trace reconstruction](Rigidity.md).
The [earlier expansion](Expansion.lean) compares inputs under a
different set of hypotheses. Neither estimate eliminates the last lift.

## What survives the finite tests

[DenominatorLift263.obstruction](DenominatorLift.lean) gives a
two-step constraint. If uᵢ, vᵢ, bᵢ, bᵢ₊₁ are units modulo 3, then

    gᵢ₊₁ uᵢ₊₂ ≠ gᵢ uᵢ    modulo 3.

The middle numerator may be zero modulo 3. For clean steps this
forbids an immediate two-step return to the same nonzero residue.
At 2, odd v,b,g force opposite numerator parity.

The [coprime model](lifts.py) strengthens the [earlier example](Frequency.md).
Keep its squarefree prime product R and stage endpoints s and s+1.
Put M = gcd(s,R), N = gcd(s+1,R), let E,X be the products of entering
and exiting primes, and set f = EX, g = E². From u = s/M advance to
the least prime at least u+floor(√u) as long as it lies below
g(s+1)/N. Use clean steps with fixed multiplier M, then the designated
loss to (s+1)/N. This is a paper model with exact finite checks.

For growing R ≤ s^(1/4) eventually, the initial u exceeds R. Since
2 participates, f ≥ 2 and the target is at least twice the starting u.
The [prime number theorem](https://mathworld.wolfram.com/PrimeNumberTheorem.html)
gives a next prime at relative distance o(1). The last prime lies
strictly between half the target and the target for large s, so is
coprime to it. The model satisfies the adjacent gcd identities,
the multiplier update, escape and rates tending to one. Each stage
retains just one unit. Above any fixed cutoff the clean climbs still
give at least order s² total upward variation over stages s through
2s−1, since each step eventually exceeds twice the cutoff and each
climb gains at least half the stage height. The model need not
satisfy the denominator equations.

For stages 1600 through 1609 with R = 30 there are 887 edges.
Track all denominator residues through the two recurrence equations,
requiring reducedness at the tracked primes and the specified portions
of the multiplier and shared factor. The model assumes one copy of
each tracked prime in qL and q coprime to R. Solve linear congruences
by their gcd, retaining all singular branches. An empty set proves
incompatibility with these local conditions. A surviving residue path
does not certify an integer lift.

| Tracked prime | First failed edge mod p | mod p² | mod p³ |
|---|---:|---:|---:|
| 2 | 2 | 2 | 2 |
| 3 | 159 | 159 | 157 |
| 5 | 6 | 6 | 6 |

Every edge individually passes modulo 3 and modulo 5. At edges
158–159 the clean triple 283,307,331 violates the Lean obstruction.
Separate stages 1001 through 1023 with R = 2p fail at edge 9 for
p = 7 and edge 14 for p = 11 at all three precisions.

**Why local identities alone cannot finish the proof.** For P a
product of tracked primes, take the signed state (1+Px,P). An input
P with cancellation P² gives (x,1). Input −P with cancellation one
gives the negative of the original state. Repeat to close the loop.
Four clean steps with inputs 1,−1,1,−1 can be inserted at (x,1).
[The ring identities](DenominatorLift.lean) work modulo every
modulus. The tests include P = 30. The construction violates positivity
and the asymptotic conditions. It defeats an increasing cost argument
based solely on those modular equations.

## Checks and research context

Run `python3 lifts.py` and the [complete checks](Mass.md).
[Tests](test_lifts.py) replay the [fixed census](Fixed.md) for seed
denominators through 256 and offsets 0 through 4. All 60,711 steps
in 31,922 nonempty windows reconstruct backward. Here L starts at
the seed denominator and the shifted sum starts at −u, so its
numerator over L equals −U. This diagnostic tracks 2,3,5,7,11,13
as soon as they become old, including primes acquired during a window.
It finds 14,543 matches, 9,029 entries, 1,770 subsequent exits and
113 entries after a previous exit. There are 35 windows with at least
two completed entry-to-exit events, possibly at different primes.
These are finite controls. No start-6 enumeration was used.

The upstream review covered the [263 reduction](https://github.com/lefttosolve2/open-math-agents/pull/302649),
[merged substep](https://github.com/lefttosolve2/open-math-agents/pull/316094),
[closed sibling](https://github.com/lefttosolve2/open-math-agents/pull/325362),
[243 telescoping proof](https://github.com/lefttosolve2/open-math-agents/pull/312562)
and [competing proposal](https://github.com/lefttosolve2/open-math-agents/pull/313923).
The primitive-divisor theorem of [Ingram and Silverman](https://arxiv.org/abs/0707.2505),
the finite-field square patterns of [Goksel and Micheli](https://arxiv.org/abs/2403.19642)
and the perfect-power results of [Ostafe, Pottmeyer and Shparlinski](https://arxiv.org/abs/1907.12057)
concern iteration of fixed maps. Here each inverse discriminant changes
with u,x,g. No direct application was found and no priority is claimed.

The next test is to use the **same positive lift** through overlapping
windows, combining the separation estimate with an independent residue
condition on the terminal denominator. A bound on the number of lifts
alone cannot exclude a unique surviving orbit. Unbounded permanent
gains also remain possible under the original hypotheses.
