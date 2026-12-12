# Proof handoff

Read [GOAL](GOAL.md) and run `python3 scripts/status.py --local-only`. Keep this page to the current proof, next independent action and blockers. [Filing inventory](filings.json) holds checked files, receipt and PR numbers, competition, permission, platform state and deadlines. Run `python3 scripts/inventory.py list` for the live local view.

<!-- filing-inventory -->

## Waiting on the platform

Use the [filing workflow](RUNBOOK.md#filings) to update the inventory. Keep pending writes with one owner. Reconcile a timed-out write before attempting another.

Staged submissions whose watchers file them at the merge.

| Problem | Staged file | Waiting for |
| --- | --- | --- |

## Checked, not filed

Record a prerequisite, checked blob, evidence and next UTC check in the inventory. Keep a linked proof or problem note.

## In progress

**Erdős 99 H1 — construct the convex polygon energy proof by removing positive runs.** Timer: proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.lean [Notes](problems/erdos99/Normalization.md). New idea on December 12. On a consecutive positive run bounded by zeros subtract the chord hinge scaled by the minimum height ratio. This decreases support and preserves nonnegative mixed energy without triangulation. Use finite sums for the stress and Farkas steps and reuse the H2 plane graph modules within the file limit.

For one active proof use `**Problem — remaining obligation.** Timer: proofs/target.lean` followed by a link to the problem notes. The target must match the active clock. Record the halfway decision with `pace.py half`.

## Offline fallback

- Offline action: Rank local upstream statements and cached single-leaf routes. Verify competition online before proceeding.
- Offline inputs: `scripts/pipeline.py`, `filings.json`, `CANDIDATES.md`, `../open-math-agents/.git/HEAD`
- Offline tools: `git`, `python3`
- Offline command: `python3 scripts/pipeline.py --offset 160 --limit 40`

## Finished

Keep [landed work](PLAN-finished.md), [parked obstacles](PARKED.md), [skipped paths](SKIPPED.md) and [active rivals](LEADS-ACTIVE.md) separate. Remove stale records when circumstances change. Archive detailed diagnostics in the problem notes.
