# Permanent growth and the cost of prime reuse in Erdős 263(i)

The unrestricted problem remains open here. The new results separate
a jump that survives all subsequent decreases from a temporary peak.
They also identify which prime powers have to recur when the permanent
jumps stay bounded.

## Input-only results

Let Aᵢ = 2^(2^i), assume bᵢ is a positive integer with Aᵢ/bᵢ → 1,
and write Lᵢ = lcm of all earlier inputs, Wᵢ = Lᵢ/bᵢ, Bᵢ = bᵢ/Aᵢ.
A prime is old once it divides Lᵢ. Say that a prime matches at i
if its exponent in bᵢ equals its **positive** exponent in Lᵢ.

**Repeated maximum exponents.** Suppose some fixed C satisfies

    for every sufficiently late i, some j > i has Wⱼ ≤ Wᵢ + C.

Then a rational sum forces all but finitely many primes occurring in
the inputs to match infinitely often. Equivalently, if infinitely many
of these primes have only finitely many matches, the sum is irrational.
[ReturnCost263.irrational](ReturnCost.lean) uses groups of arbitrarily
many such primes above any prescribed cutoff. This includes primes
which recur forever but always with a strictly larger exponent.
[Permanent263.irrational](Permanent.lean) covers the simpler finite-use case.

**Sparse exceptions.** Allow Wⱼ ≤ Wᵢ + C + Eᵢ with Eᵢ ≥ 0. For every
positive integer K, choose K distinct primes larger than K which occur
in the inputs. The choice may depend on K but is fixed as n increases.
Let H(n) count inputs before n divisible by at least one selected prime.
[Soundness in Lean](SparseReuse.lean) proves irrationality if for every
K there is such a choice with

    (H(n) + ∑_{i<n} Eᵢ) / Wₙ → 0.

The formal hypothesis uses every positive constant multiplier on the
numerator. Neither criterion bounds all immediate jumps Wᵢ₊₁ − Wᵢ.
Both concern unbounded future time. A finite sample cannot certify the
hypothesis about every sufficiently late i.

### A distinction from the previous jump criterion

Here is a paper example using the [coprime rounding construction](Mass.md).
Target B₂ⱼ = 1+1/√j and B₂ⱼ₊₁ = (1+1/j)/B₂ⱼ for sufficiently large j,
with pairwise coprime inputs and additive rounding errors O(j⁻³) in
the ratios. The pair products telescope up to a convergent correction
whose relative tail is O(j⁻²). Thus for a fixed c > 0,

    W₂ⱼ   = c (j − √j + 1 + O(j^(-1/2))),
    W₂ⱼ₊₁ = c (j + 2√j + O(j^(-1/2))).

Indeed L₂ⱼ/A₂ⱼ = c j (1+O(j⁻²)). Each late even position is a strict
future minimum. Its immediate increase is asymptotic to 3c√j, and
its next even value exceeds it by c+o(1). The old sum of relative
large exits diverges for every fixed threshold. Here the bounded
permanent increase and finite use of each prime give irrationality.
There are infinitely many distinct primes since the inputs are
pairwise coprime and eventually exceed one. This example makes no
claim about other sufficient criteria.

## Disjoint accounting

Under rationality use the [joint orbit](Joint.lean). Write the tail
Tᵢ = uᵢ/vᵢ in lowest terms, Uᵢ = qLᵢTᵢ for a fixed clearing integer q,
fᵢ = gcd(Lᵢ,bᵢ), gᵢ for reduced cancellation, and rᵢ = bᵢTᵢ₊₁/Tᵢ.
We have Uᵢ − qWᵢ → 0, Uᵢ → ∞ and rᵢ → 1.

Over any interval [m,n), products taken on that interval satisfy

    (∏f) Bₙ Wₙ = (∏B) Bₘ Wₘ,
    (∏g) uₙ Uₘ = (∏f) Uₙ uₘ,
    (∏gf) uₙ Uₙ = (∏r)² uₘ Uₘ.

The first two are checked in [ReturnCost.lean](ReturnCost.lean),
the third in [Budget.lean](Budget.lean). If m is a strict future
minimum of W and a factor d is reused by step n−1, then
Bₘ ∏B > d Bₙ. This is a lower bound on growth before a loss.
It gives no deadline forcing a loss.

Put Vᵢ = min_{j≥i} Uⱼ. Define Jᵢ to equal Vᵢ₊₁−Vᵢ if that exceeds K,
and zero otherwise. Fix a group of K old primes p₀,…,pₖ₋₁ larger
than K. Set P = K + ∏p. Let Iᵢ be one when some selected prime
divides fᵢ and Uᵢ but fails to divide Uᵢ₊₁, and zero otherwise.

[Retained263.account](Retained.lean) proves for all a after the group
is old and all n ≥ a with Uₙ = Vₙ that

    Uₙ ≤ Uₐ + P + (P+1) ∑_{a≤i<n} (Jᵢ + (P+K) Iᵢ).

Choose a CRT block of K consecutive heights beginning at or above
Uₐ, with the j-th height divisible by pⱼ. Take the last observation
below the end-exclusive boundary and the first subsequent minimum
attained by n. If the retained jump does not exceed K, the first
height lies in the block and its prime cannot divide the next
minimum. The identity fᵢUᵢ₊₁ + qLᵢ = bᵢUᵢ forces reuse between
those observations. Restart at the attained minimum. The charged
half-open intervals are disjoint, and simultaneous hits count once.

For sparse exceptions take K ≥ 2(qC+2), positive. When V increases,
Uᵢ = Vᵢ. Comparing with the later input in the hypothesis gives
Jᵢ ≤ 2qEᵢ eventually. The sum of the Iᵢ is bounded by H(n). The
displayed inequality cannot hold along arbitrarily late minima
because Uₙ/Wₙ → q there. For bounded permanent gains J vanishes
eventually for suitable K. Every such group must then have infinitely
many exits and hence a member with infinitely many re-entries.

## The cost of returning

[Reentry.lean](Reentry.lean) proves that a switch in either direction
for divisibility of U by a prime p with p^k dividing Lᵢ forces p^k
to divide fᵢ. For k ≥ 1 a switch from absent to present also forces

    p^(k+1) | gᵢ,      p^(2k+1) | gᵢ fᵢ.

Use Uᵢ = Mᵢ uᵢ. If p enters the multiplier, use Mᵢ₊₁fᵢ = Mᵢgᵢ.
Otherwise it enters the reduced numerator, so the reduced denominator
loses its old power and the [persistence lemma](Persistence.lean)
applies. At any earlier minimum Uₘ and late enough t with rₜ < 2,
a re-entry at t costs a peak 2Uₜ > p^k Uₘ. The peak bound permits
long excursions before a return.

If k is the full old exponent and p does not divide q, then bᵢ
cannot contain p^(k+1) on entry. Otherwise the scaled recurrence
would force p^(k+1) to divide qLᵢ. This gives the matching exponent
criterion. The exceptions among old primes larger than both q and K
number at most K−1, since any K would contradict the group result.

## Adversarial checks

Run `python3 retained.py` from this directory. The [diagnostic](retained.py)
reports exact rational rates, the reduced and LCM states, signed jumps,
finite suffix minima, prime factor changes through gcds and accumulated
costs. A trial beginning with a freely selected reduced tail uses its
denominator as q and starts with L=1 by default. These initial conditions
need not be compatible with the earlier dyadic inputs.

The hybrid census uses the [progression method](Decisive.md) to depth
five at start 5, followed by deterministic continuation of every
surviving representative. Multiplicities account for common scalings.
The exhaustive counts of initial triples are

| Start | Edge depths | Counts |
|---|---|---|
| 3 | 0–1 | 65, 0 |
| 4 | 0–8 | 294930, 36519, 4683, 715, 92, 29, 3, 1, 0 |
| 5 | 0–5 | 104152957025, 12505123046, 1271157247, 143965345, 17296814, 4429114 |
| 5 | 6–11 | 851028, 227247, 61750, 16906, 3549, 907 |
| 5 | 12–17 | 210, 62, 20, 7, 1, 0 |

The final start-5 seed is (4141127173,29,28). Its observation word
runs down through 12. The next input leaves the band. Independent
denominator replay and the [backward test](History.md) verify the
failure and absence of an immediate predecessor in the bands.
No fixed start need be beyond the unknown convergence threshold.

Three challenges to local explanations are worth preserving.

* At start 3 the reduced seed 25/6547 gives U = 25,28,27 on two
  clean edges. The immediate gain of 3 retains only 2 within the
  observed window. At the same start 8/2071 gives U = 8,9,1,
  with f=g=10 on the second edge. The first rise retains nothing.
* A variable-jump CRT search checked 1,200 candidate extensions
  from a pool of 21 primes. It solves the earlier updates modulo
  each new height and lifts the combined residue to a dyadic starting
  denominator. The best trial at start 8 had successive U values
  113,127,139,149,157,163,179,193. All seven transitions have
  f=g=1. The next centered height fails the ratio test. This is a
  search over selected lifts, with no claim of exhaustiveness.
* The [constant-rise construction](Reduced.md) also rules out a
  universal deadline expressed as a fixed relative gain on arbitrary
  finite restarts. Given any factor F > 1, choose coprime u,d with
  d arbitrarily large and d/u arbitrarily small. Take a length L
  with Ld > (F−1)u, then choose the starting index large enough
  for the two grid bounds there and the initial cap. The clean gain
  exceeds F. The example says nothing about a fixed infinite path.

## Weighted products

[WordHeight.lean](WordHeight.lean) gives a separate global restriction
on the [geometric mean](Radical.md). For an infinite path, put
Gᵢ = Rᵢ/(2Aᵢ). If Gᵢ = a/d is rational with d positive, then
**a ≥ Aᵢ**. Moreover for any k, put D = 2^k and let H be the product
of the next k heights starting at i with exponents D/2,...,1. Then

    gcd(a^D, H d^D) Aᵢ^D ≤ a^D.

The one-step rounding gap and the ratio band give Aᵢ ≤ 4a by
integrality. Apply this bound at i+k using Gᵢ₊ₖ = a^D/(H d^D).
If a < Aᵢ then 4(a/Aᵢ)^D tends to zero, a contradiction. Cancelling
common factors at the terminal index now gives the gcd bound.
This uses arbitrarily long words and is conditional on rationality
of Gᵢ. Rationality of the reciprocal sum does not currently give that
extra premise. [Corvaja and Zannier](https://arxiv.org/abs/math/0403522)
treat powers of a fixed algebraic number. The varying product H is
an obstacle to applying that result here.

The literature and upstream check included the
[formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/263.lean),
[merged 263 reduction](https://github.com/lefttosolve2/open-math-agents/pull/316094)
and [later closed proposal](https://github.com/lefttosolve2/open-math-agents/pull/325362).
The CRT argument builds on the localized [record method](Routes.md).
No priority claim is intended.

## Remaining gap

The proposed little-o upper bound on the [large last-exit mass](Mass.md)
has not been proved under rationality. The new bound concerns retained
height and explicitly allows the alternative of frequent prime reuse.
For an eventually clean orbit it forces unbounded permanent rises.
In the bounded-permanent-rise case it forces recurrent matches and
costly peaks for almost every old prime. Neither conclusion contradicts
the original limit by itself.

The next question is whether the growth needed to finance those
peaks is compatible with the frequency of matching exponents on the
same orbit. The accounting constants depend on the product of the
selected primes, so taking larger groups alone gives no uniform
contradiction. See [Mass.md](Mass.md) for all replay commands.
