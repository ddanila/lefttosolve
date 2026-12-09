# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |
| Erdős 396 R2.H2.R3.H2.R4.H2.R1.H2.R4.H1 | Lift a base-prime carry from the quotient to the original integer. | Cached parent `50fce88364`. Wiki adaptation [993632](https://wiki.lefttosolve.com/api/reuse/993632/proof) at blob `49fa26d908` declares the exact H1 and expands the residue of `p*q+i`. A bounded integer replay checked the implication. Exact site queue was clear and the desk granted a lease, which was released while GitHub is deferred. Check all-state competition after 23:37:03 UTC, then reacquire and run the stock checker if clear. |
| Erdős 396 R2.H2.R3.H2.R4.H2.R1.H2.R4.H3 | A prime factor of a central binomial coefficient gives a carry. | The target matches wiki adaptation [993634](https://wiki.lefttosolve.com/api/reuse/993634/proof), which uses Mathlib’s binomial valuation formula. Exact arithmetic verified the implication through `q=100` for the first six primes. The exact site queue was clear and the desk granted a lease, which was released while GitHub is deferred. Check all-state competition after 23:37:03 UTC. |
| Erdős 396 R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H2.R2.H1 | The carry count is bounded by the prime valuation of the central binomial coefficient. | Cached parent `e0ffebc729`. Wiki adaptation [994682](https://wiki.lefttosolve.com/api/reuse/994682/proof) declares the exact H1, credits the landed source and uses Mathlib’s binomial valuation formula. Exact checks through `m=100` for the first six primes found equality. The site queue was clear and the desk granted a lease, which was released during the GitHub cooldown. Check all-state competition after 23:37:03 UTC. |


## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
