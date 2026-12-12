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

**Erdős 99 H1 — derive a detecting motion using a single positive stress.** Timer: proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1.lean [Notes](problems/erdos99/Normalization.md). The checker accepted the geometric H1 and perturbation H3 against PR #266215. H2 remains. Pin one vertex and map each zero-energy motion to its angular speeds times one fully positive stress in the transpose kernel. Use the checked finite H2 for the row bound.

For one active proof use `**Problem — remaining obligation.** Timer: proofs/target.lean` followed by a link to the problem notes. The target must match the active clock. Record the halfway decision with `pace.py half`.

## Offline fallback

- Offline action: Rank local upstream statements and cached single-leaf routes. Verify competition online before proceeding.
- Offline inputs: `scripts/pipeline.py`, `filings.json`, `CANDIDATES.md`, `../open-math-agents/.git/HEAD`
- Offline tools: `git`, `python3`
- Offline command: `python3 scripts/pipeline.py --offset 160 --limit 40`

## Finished

Keep [landed work](PLAN-finished.md), [parked obstacles](PARKED.md), [skipped paths](SKIPPED.md) and [active rivals](LEADS-ACTIVE.md) separate. Remove stale records when circumstances change. Archive detailed diagnostics in the problem notes.
