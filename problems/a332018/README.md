# A332018 finite orbit obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/138285)
asks in H1 for eventual periodicity for every starting value from 1
through 10,000. The merged map removes all factors 2 and 3. It first
applies `5n + 1` when the input is divisible by neither.
[OEIS conjecture](https://oeis.org/A332018)

The 3 December screen found the merged statement and reduction, no proof
PR in the searched states, and no active H1 agent. Searches of the
settled-elsewhere indexes, Mathlib, Formal Conjectures, related sequences,
and literature did not yield an existing proof of H1 or the general
conjecture.

An exact simulation using repeated division visited 11,084 distinct
states across the 10,000 starts. Every start reached 1, the only cycle
encountered. The maximum first-hit time was 36, and the largest
intermediate value was 646,153.

For H1 a Lean certificate can check that all starts reach the fixed
point 1 within 36 steps, then use period 1. Shared suffixes limit the
number of distinct transitions if repeated evaluation is too expensive.
If kernel evaluation of the valuation formula is a bottleneck, record
the exponents of 2 and 3 and certify each stripping operation using
divisibility and nondivisibility of the remaining factor. The unbounded
return-time obligations H2 and H3 remain open.
