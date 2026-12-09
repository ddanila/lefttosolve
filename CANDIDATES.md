# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## A307211 sieve screen

Upstream `7cb305d124` has the statement `34b67ef626` and neither the exact root proof nor R1 reduction. The site queue was clear and open #101215 changes only the statement. Enumerating all residue tuples up to independent signs via the Chinese remainder theorem gave maximum first open values 2, 6, 12, 24, 42, 75 and 90 for primes 2 through 17. These satisfy the stated bounds on that range.

The first proposed bound implies binary Goldbach for every sufficiently large even integer `2c`. By Bertrand's postulate choose a prime `P` between `ceil(sqrt(2c))` and twice that integer. The bound supplies a positive open `d ≤ P^(7/4)`, which is less than `c-1` for sufficiently large `c` because `P = O(sqrt(c))`. Then both `c-d` and `c+d` are greater than 1 and at most `P²`. A prime divisor at most `P` of either would violate one of the two excluded residue classes. Each number is therefore prime. This is the unbounded obstacle. [OEIS A307211](https://oeis.org/A307211)

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |


## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
