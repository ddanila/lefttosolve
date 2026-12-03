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

Direct kernel evaluation of the merged valuation formula passed a
100-start sample. The full run hit the 7 GiB cap after 83 seconds,
with peak process RSS 13,288,740 KiB including shared mappings.
The replacement strips powers using bounded structural recursion.
For every transition it checks that multiplying the remainder by the
recorded powers recovers the input and that the remainder is coprime
to 2 and 3. Lean proves that these checks recover the exact merged map.
The official checker accepted the corrected 18,948-byte proof in 82
seconds on 2026-12-03, including the prerequisite build.

Regenerate the accepted certificate with
`python3 problems/a332018/generate.py` from the repository root.

The checked proof was filed as [PR #186877](https://github.com/lefttosolve2/open-math-agents/pull/186877).
