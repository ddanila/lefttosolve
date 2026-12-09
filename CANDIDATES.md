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
| Tarski exponential field R1.H2 | A nonempty exponential-polynomial zero set has a witness at a regular zero of a square system. | The refreshed wiki lists adaptation [1042391](https://wiki.lefttosolve.com/api/reuse/1042391/proof). The 28,146-byte download declares the exact H2 and credits a landed proof at blob `97a1a1da12`. Its target reduction is `65fe3cac52` at `fcfc25f0ed`. The 22:51 UTC exact receipt search was clear. The source diff confirms that the adaptation changes only the reduction import and theorem target and adds attribution. The two upstream H2 definitions are textually identical. A singular input `(exp x - 1)^2` at zero has the required regular witness `exp x - 1`. The 22:55 UTC wiki frontier showed the leaf open and unclaimed, with no failure entries. Check all-state competition after 22:59:41 UTC, then claim and check cached blob `08c5e48626` if clear. |


## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
