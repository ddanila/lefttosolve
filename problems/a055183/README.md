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

## Covering counts with two labels

[Lags.lean](Lags.lean) gives a separate route to the root. Take any label
v absent at stage t and present at stage t+1. List all reports of v in
chronological order, starting at rank zero and including repetitions.
If report r comes from stage t+i, put i+r in the skip set. Ignore zero.

Indeed, write R(j) for the number of reports before stage j. At stage
t+i+1 the count is i+R(t+i+1). For i positive its previous value was
i−1+R(t+i). Thus the positive counts skipped by this update are exactly
i+r for R(t+i) ≤ r < R(t+i+1). At birth the same rule works after
removing zero. By stage t+D+1 the count is at least D+1. So the skip
set through lag D detects exactly which positive counts up to D+1
this label failed to attain.

For two labels born from stages t and u, disjoint positive skip sets
through D+1 imply every integer in [1,D+1] occurs by stage max(t,u)+D+2.
The labels may vary with D. The proof uses the report recurrence from
[our R2](../../reductions/oeis-a055183.R2.lean), which credits
@istamenkovic's seed-four work. Neither label needs to be a record.

Run `scripts/capped.sh python3 problems/a055183/pairs.py`. For each
target B = D+1, the search uses labels with first report before B.
It checks the union against a separate bitmap of actually attained
counts in the same replay through stage 2B.

| B | v | w | t | u | Skips by v | Skips by w |
|---:|---:|---:|---:|---:|---:|---:|
|16|22|1|12|0|2|5|
|32|60|52|26|28|7|12|
|64|202|203|60|57|7|8|
|128|564|536|115|120|11|13|
|256|1673|1067|254|222|16|18|
|512|3905|4287|457|487|21|23|
|1024|12334|9054|1003|803|33|40|

Lean 4.33.1 checked `skip_iff`, `pair_cover` and `cofinal_pairs` with
autoImplicit disabled, importing the statement (blob b3441708fe) and
the local R2 (blob 1bd8f8655c) under their OMA module names. The axiom
reports contain only propext, Classical.choice and Quot.sound. The
table is external evidence. No uniform bound on intersections of skip
sets has been established. This criterion does not prove R2.H2.
