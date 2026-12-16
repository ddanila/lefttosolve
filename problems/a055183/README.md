# A055183 — accumulated frequency lead

Research rationale. The existing R1 route uses induction after a fixed prefix.
R2 gives a finite bound at **every** horizon, even if the remaining growth
question stays open. It adapts the seed-four shadow lemma in
[@istamenkovic's R3](https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/oeis-a055180.R3.lean)
to [seed five](https://oeis.org/A055183).

Fix a label x. Let r be the largest count among other labels, floored
at five. Sum the positive part of count(x) minus r over stages before T
to get A. Let B be the largest count at T, floored at five.
If m is missing at T+1, the other counts must catch up to each record
within m steps. Otherwise the shadow lemma with both labels equal to x
contradicts strict growth. Pad r after T by B and telescope the shifted
differences. This gives A ≤ mB, hence every positive integer below A/B
occurs by T+1. Lean checks the bound in gap_bound.

Run `scripts/capped.sh python3 problems/a055183/check.py` for label 1.
The recurrence adds one per existing label and one per frequency report.
These measurements are exploratory.

| T | A | B | Guaranteed through |
|---:|---:|---:|---:|
|100|1500|467|3|
|300|15169|2209|6|
|600|53734|6119|8|
|1200|195608|16546|11|
|2400|724485|45124|16|

H2 remains open. A sufficient next step would be to bound B above
and the sum of leads in the last half of each dyadic interval below
by powers of T with strictly larger exponent for the sum. The samples
cannot establish such estimates.
