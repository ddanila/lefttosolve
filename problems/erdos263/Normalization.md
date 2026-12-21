# Erdős 263(i) — an exact test on reduced partial sums

**The unrestricted proof remains open.** The most useful outcome is an
integer test for a single proposed denominator. It detects rationality
even along a subsequence. A separate gcd criterion rules out some
sequences without knowing the proposed denominator.

Assume positive integer inputs bᵢ with Aᵢ/bᵢ → 1, where Aᵢ = 2^(2^i).
Write Pᵢ/Dᵢ for the sum strictly before i in lowest terms, starting
at 0/1. This D is the reduced prefix denominator throughout this note.

## A test with no hidden orbit variables

For each positive trial denominator r compute

    Jᵢ(r) = floor(r Dᵢ/bᵢ) + 1.

Say that r passes at i if

    bᵢ ≤ r Dᵢ    and    Dᵢ divides r Pᵢ + Jᵢ(r).

The strict upward rounding matters when division is exact.
[PrefixTrap263.criterion](PrefixTrap.lean) proves that the reciprocal
sum is rational **if and only if some fixed r passes infinitely often**.
For a rational sum a/q in lowest terms, q passes at every sufficiently
late index. The test only uses the current input and its past.

[PassSpectrum263.spectrum](PassSpectrum.lean) gives more. At every
sufficiently late i, simultaneously for all positive r with

    r q 2^i ≤ bᵢ,

r passes exactly when q divides r. In particular the least passing
denominator eventually equals q. For an irrational sum the least
passing denominator escapes every fixed finite range, counting an
empty set as infinity. These last statements follow by fixing a finite
range and using bᵢ/2^i → ∞. The cutoff theorem concerns a genuine
rational orbit. It does not assert an effective starting index.

### Why the test works

Take the [joint orbit](Joint.lean) with reduced tail uᵢ/vᵢ, true
cancellation gᵢ and a/q = u₀/v₀. Define

    Zᵢ = a Dᵢ − q Pᵢ,     hᵢ = gcd(Zᵢ,q Dᵢ),     dᵢ = gcd(q,Dᵢ).

[PrefixScale263.normalize](PrefixScale.lean) proves

    hᵢ uᵢ = Zᵢ,    hᵢ vᵢ = q Dᵢ,    dᵢ | hᵢ | dᵢ².

Indeed gcd(hᵢ,q) divides Dᵢ and gcd(hᵢ,Dᵢ) divides q by
reducedness. Their product is divisible by hᵢ. Thus there are only
as many choices for hᵢ as divisors of dᵢ, before other constraints.
A single choice remains if dᵢ = 1.

The exact recurrence gives

    0 < bᵢ Zᵢ − q Dᵢ = hᵢ gᵢ uᵢ₊₁ < q² 2^i

eventually, using [prefixSmall](Horizon.lean). This pins down Zᵢ
by integer division since q² 2^i < bᵢ eventually. Multiplication by
m preserves the same rounding when m q² 2^i ≤ bᵢ. Conversely, if q
and r both pass with numerators a and c and 2qr < bᵢ, then
r Jᵢ(q) and q Jᵢ(r) agree modulo Dᵢ and both lie below Dᵢ. Therefore
ra = qc, forcing q | r when a/q is reduced.

For the converse to the rationality test, each pass gives an integer c
such that

    0 < c/r − (Pᵢ/Dᵢ + 1/bᵢ) ≤ 1/(r Dᵢ).

For fixed r the right side tends to zero on passing indices by the
size condition. The integers c then converge to r times the sum.
An isolated pass proves nothing about the infinite sequence.

For a reduced c/r with 2r < Dᵢ, the same inequality gives a strict
Legendre approximation. [PassSpectrum263.convergent](PassSpectrum.lean)
uses [Mathlib's Legendre theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/DiophantineApproximation/Basic.html#Real.exists_rat_eq_convergent).
Consequently `small_passes` in [normal.py](normal.py) can enumerate
all such fractions using the continued fraction of the updated partial
sum, checking both pass conditions on each candidate.

## A centered divisor obstruction

[CenterDivisor263.irrational](CenterDivisor.lean) proves irrationality
if for some fixed positive integer K, infinitely often

    Dᵢ ≤ K bᵢ gcd(Dᵢ,bᵢ−1).

Indeed the common divisor divides the signed integer
(bᵢ−1) Zᵢ − q Dᵢ = hᵢ(gᵢ uᵢ₊₁ − uᵢ). This integer cannot vanish once
uᵢ > 1, since then uᵢ would divide its own reduced denominator.
Its absolute value is |rateᵢ−1| Zᵢ with rateᵢ → 1. Thus rationality
requires gcd(Dᵢ,bᵢ−1) = o(Dᵢ/bᵢ). This permits a test even when the
[earlier bounded-ratio hypothesis](Lifts.md) fails.

For example, on paper choose pairwise coprime inputs with bᵢ ≡ 1
modulo bᵢ₋₁ and bᵢ/Aᵢ = 1+1/i+O(1/i²) at all large indices.
Then Dᵢ is the product of earlier inputs, Dᵢ/bᵢ is asymptotic to a
positive constant times i, and the gcd contains bᵢ₋₁. Here is an
existence argument. Begin with ones up to a sufficiently large index.
Choose bᵢ = 1+t bᵢ₋₁ within Aᵢ/i² of Aᵢ(1+1/i). Each prime dividing
an earlier input other than bᵢ₋₁ excludes one residue of t. With w
such primes, inclusion-exclusion leaves at least L/2^w − 2^w choices
in an interval of L consecutive integers. The earlier product is at
most Aᵢ times an exponential in i, and at least w!, so w = o(log Aᵢ).
Meanwhile L is at least a constant times √Aᵢ/i². These bounds are
uniform over previous choices, hence there are admissible inputs
at every sufficiently large step. Pairwise coprimality prevents
cancellation in the partial sum. This example separates the two
stated hypotheses without any claim of priority.

## Competing denominator windows

For fixed q,D and d = gcd(q,D), two normalizations h,j satisfying the
bounds give v = qD/h and y = qD/j. If y > v, their relative gap is at
least 1/d since h−j ≥ d and j ≤ d². [ScaleWindow263.collapse](ScaleWindow.lean)
combines this with the [separation estimate](LiftGap.lean). For the
same reduced numerators and cancellations over k steps, assume the
smaller path's sum of losses is at most one, the larger terminal
denominator is less than twice the smaller path's terminal denominator,
and 2^k ≥ 2d. The initial denominators must coincide. This is a finite
uniqueness result. It cannot exclude a lone compatible path.

The numerical check propagates closed intervals backwards through
v(v+gx) = guw. To pull back [L,H], the lower endpoint is one plus the
largest v satisfying v(v+gx) ≤ guL−1. The upper endpoint uses guH.
Intersect at each step with the observed band and check integrality
and reducedness by exact forward propagation. The final outgoing step
has no guaranteed band at its endpoint.

## Moving primes and the limit of root counts

If p divides uₘ₊ₖ then vₘ₊ₖ ≡ −gₘ₊ₖ uₘ₊ₖ₊₁ modulo p. Pull this
singleton back through each quadratic, retaining all singular branches.
[MovingRoots.lean](MovingRoots.lean) proves survival of the actual
residue and at most 2^k possible residues at m. For two steps, writing
F(v) = v²+gₘ uₘ₊₁ v and t for the terminal residue, the necessary
quartic is

    F(v)² + gₘ₊₁ uₘ₊₂ (gₘ uₘ) F(v)
      ≡ gₘ₊₁ uₘ₊₁ (gₘ uₘ)² t   modulo p.

The pullback works without dividing by gₘ uₘ and can be iterated
through three or more steps. The quartic alone can forget conditions
when a coefficient vanishes. Primes persisting in every denominator
of a genuine interval already have the zero path as a witness.

[RootRange263.barrier](RootRange.lean) identifies a quantitative
limitation. The degree bound saves residues only for p > 2^k.
At sufficiently late m every such hit has k < m by the subexponential
bound on u. The product of all distinct such primes divides the
product of uⱼ for m ≤ j < 2m and is at most 2^(m²), below vₘ.
Degree counting alone therefore cannot isolate a denominator across
an interval of length vₘ by CRT spacing. Actual residue sets may
contract faster, or become empty. The result does not cap that effect.

## Finite evidence and controls

Run `python3 normal.py` from this directory. The [tests](test_normal.py)
repeat the [fixed census](Fixed.md) for seed denominators through 256
and offsets 0 through 4. Each reduced seed starts a fresh partial sum
at 0/1. The 31,922 nonempty windows give 60,711 suffix starts. The
following counts include the actual denominator at each start.

| Filter | Candidates remaining |
|---|---:|
| Divisor choices for h | 72,474 |
| Coprime to the starting numerator | 70,569 |
| Real intervals after coprimality | 62,498 |
| Modular tests after coprimality, independently of intervals | 62,326 |
| Both filters | 61,069 |
| Exact propagation through the last known band | 61,065 |
| Including the final outgoing equation | 60,719 |
| Also requiring an integral total numerator over q | 60,717 |

The sieve uses the eleven primes through 31 and intersects repeated
constraints on the same denominator. Eight suffixes allowed a second
path before checking the total numerator, all with fewer than three
remaining steps. Six alternatives survived that check. The numerator
in this last test is free to differ from the seed's numerator and the
total fraction need not remain reduced. The seed denominator passed
the integer test at 45,763 observations, giving the original numerator
at 9,109. Of those, 2,314 satisfied the small-denominator condition
and were recovered by continued fractions. These short windows are
well before any known uniform asymptotic threshold.

As a stress test, neighboring [grid constructions](Reduced.md) give
positive clean paths of lengths 3, 5 and 8. They share reduced
numerators, cancellations, starting partial sum and trial denominator.
With adjacent grid denominators v,w take q = D = vw and P = u(v+w).
Each starting tail u/y for y in {v,w} gives a different reduced total
over q. The tests verify both paths, including their bands. Here q
changes between experiments and neither path returns its own total
numerator by the initial rounding test. The [signed cycles](Lifts.md)
still survive the modular sieve. The coprime model has empty residue
sets at some starts. No start-6 enumeration was used.

## Research context and next test

The upstream review included the [merged 263 substep](https://github.com/lefttosolve2/open-math-agents/pull/316094),
[closed sibling](https://github.com/lefttosolve2/open-math-agents/pull/325362),
[merged 243 substep](https://github.com/lefttosolve2/open-math-agents/pull/312562)
and [other 243 proposal](https://github.com/lefttosolve2/open-math-agents/pull/313923).
The directly applicable external result was Legendre's theorem above.
[Hančl and coauthors](https://arxiv.org/abs/1409.1511) study generalized
continued fractions with coefficient growth assumptions.
[Hindes](https://arxiv.org/abs/1904.04709) treats random iteration.
[Green and Harper](https://arxiv.org/abs/1311.6176) study residue
restrictions across many primes. Here the sequence is deterministic
and only selected primes supply a terminal zero. No transfer from
these results to an exclusion of all paths was found.

The next concrete target is to force arbitrarily late failures of
each fixed q. One failure arbitrarily late for every q would contradict
eventual passage for the true reduced denominator. The stronger
statement that each q passes only finitely often is equivalent by
the criterion. The estimates here do not force either conclusion.
