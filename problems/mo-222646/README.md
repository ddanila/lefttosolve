# MO 222646 and skew Pythagorean triples

**Conditional obstruction to [R1.H2](https://lefttosolve.com/p/mo-222646.R1.H2).**
The [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/48703b59c37dcb867c14ad8880b87c4767d0cbf7/reductions/mo-222646.R1.lean#L50-L64)
by @stjordanis requires a colouring avoiding all monochromatic squares
arising from a particular orientation of a skew Pythagorean triple.
The shorter leg must have the **higher** 2-adic valuation, and twice
that leg must be strictly smaller than the other leg.

[Implication.lean](Implication.lean) checks that the support conclusion
below contradicts H2. It also checks that under the same premise **every**
coefficient vector `[k, k, -k]` is partition regular in the squares,
including the one used in [R1](https://github.com/lefttosolve2/open-math-agents/blob/48703b59c37dcb867c14ad8880b87c4767d0cbf7/reductions/mo-222646.R1.lean#L348-L354).
The [original question](https://mathoverflow.net/q/222646) allows other
coefficient vectors. R1 is an implication and remains logically valid
even if one premise fails. The opposite orientation in H1 is separate.

## Where the premise comes from

The December 30 preprint [Partition regularity of Pythagorean triples](https://hexagonmath.org/pdf/2612.11841v2#page=1)
was communicated by James Leng. The [version 2 record](https://hexagonmath.org/api/v1/works/2612.11841v2)
lists publication at 02:23:53 UTC, no human author claimed and no linked
formalization. The paper describes its AI origin in §2. I checked the
relevant statements and their implication, leaving the 57-page argument
as external mathematics. A same-day unverified preprint and a conditional
Lean implication do not establish an unconditional disproof.

[Theorem 1.1](https://hexagonmath.org/pdf/2612.11841v2#page=2) by itself
does not specify which leg has larger valuation. The triples (9,40,41)
and (20,99,101) show why this matters. Use the **weighted** conclusion
at the start of [§19](https://hexagonmath.org/pdf/2612.11841v2#page=56)
before passing to the ordinary triangular average.

1. Restrict a finite colouring of the rationals to positive arguments.
   Take the closure of its positive rational dilations in the product of
   discrete finite colour spaces. One can keep the other coordinates as
   well. This is a compact metrizable system. The positive rationals form
   a countable abelian group, so an invariant probability measure exists
   and one can choose an ergodic component. Read colour at coordinate 1.
2. Apply the claimed weighted conclusion to this system. Its inputs are
   [Corollary 17.2](https://hexagonmath.org/pdf/2612.11841v2#page=46),
   [Theorem 17.3](https://hexagonmath.org/pdf/2612.11841v2#page=49)
   and [Corollary 18.2](https://hexagonmath.org/pdf/2612.11841v2#page=50).
   By [§5.1](https://hexagonmath.org/pdf/2612.11841v2#page=8), the
   monochromatic probability is the successive limit of the weighted
   averages of intersections. Sum the product formula over the finitely
   many colour classes. A positive limit requires at least one supported
   grid with a monochromatic triple for some point in the orbit closure,
   even restricting to L ≥ 9. Otherwise every such average is zero.
3. On the [§4 grid](https://hexagonmath.org/pdf/2612.11841v2#page=6)
   the parameters are u = Qm + 1 and v = Qn + b. Here Q is even,
   0 ≤ b < Q, 4 divides q₁, and b ≡ q₁/2 modulo q₁²/2. The support has
   log(m/n) ≥ L. The three coordinates are 2uv, u² − v² and u² + v².
   These consequences are the explicit premise `Skew.WeightedSupport`.
   [The source](https://hexagonmath.org/src/2612.11841v2) gives the grid
   on lines 446–467 and the weighted conclusion on lines 5098–5104.

## What Lean checks

* `grid_of_support` uses stabilization on just those three coordinates
  to move from the closure to one actual rational shift. The congruence
  makes b even, so u is odd and v is even.
* `sector` uses exp(x) ≥ 1 + x to get m ≥ 10n and hence u ≥ 5v.
  This suffices for 4uv < u² − v².
* `liftColour` constructs a rational colouring by taking a subsequential
  limit of colourings at factorial dilates, applied here to x ↦ χ(x²).
  After choosing the rational shift d, take one index where all three
  coordinates have stabilized and the factorial clears the denominator
  of d. This gives one positive integer scale t for all three sides.
* `geometry` checks the Pythagorean identity, the strict size bound
  and the strict valuation order at every positive integer scale.
  Multiplying by t adds the same valuation to each leg.
* `obstruction` derives ¬H2. `excluded` uses the exact
  [definition of PRSq](https://github.com/lefttosolve2/open-math-agents/blob/48703b59c37dcb867c14ad8880b87c4767d0cbf7/statements/mo-222646.lean#L32-L34)
  credited to Sudharsan Rajendiran. Both take `WeightedSupport` as a
  hypothesis. No weighted recurrence theorem is asserted as an axiom.

## Replay

Use the [upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/48703b59c37dcb867c14ad8880b87c4767d0cbf7)
for `UPSTREAM`, and the version 2 PDF and extracted TeX source for the
other two arguments. With Lean 4.33.1 and the upstream Mathlib on
`LEAN_PATH`, run from this repository.

```sh
P=problems/mo-222646
scripts/capped.sh timeout 1800 python3 "$P/check.py" "$UPSTREAM" "$PDF" "$TEX"
scripts/capped.sh timeout 1800 lean "$P/Implication.lean"
```

[check.py](check.py) matches the upstream files and both definitions,
checks both Hexagon hashes, and tests 4,320 instances of the simplified
support inequalities at different scales plus both orientation controls.
The instances check arithmetic only. All seven Lean axiom reports showed
only `propext`, `Classical.choice` and `Quot.sound`.

## Desk status

At 05:51:32 UTC the assignment request failed with HTTP 503 and
Cloudflare error 1102. [The request log](../../reviews/2026-12-30-desk.tsv)
identifies the response. Both team checks were empty. No note, report
or proof was sent and the assignment request was not repeated.
