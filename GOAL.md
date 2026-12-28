# Goal

Resolve open [Left to Solve](https://lefttosolve.com) problems with accepted Lean proofs. Count merged roots, merged leaves and completed trees separately. A receipt acknowledges a submission. Only upstream evidence establishes a merge.

## Start here

Read this file and [PLAN.md](PLAN.md) at handoff. Run `python3 scripts/status.py --local-only`. Resolve urgent filings, uncertain writes, failed checks and expired budgets first. If blocked, record the exact dependency, owner and next UTC check and continue independent work. Check [the runbook](RUNBOOK.md) only for the task at hand.

Work on one proof at a time. Waiting for the platform leaves the proof slot free. Group routine checks about every two hours. Recheck urgent filings immediately. Keep one independent offline action in PLAN.md. Declare the whole project complete only with current evidence that every problem is resolved.

## Picking a problem

1. Prefer a screened root in [CANDIDATES.md](CANDIDATES.md). Look for explicit witnesses, counterexamples, bounded computation, short mathlib arguments and families sharing a technique. Include older overlooked statements.
2. Run `python3 scripts/pipeline.py --live` when leads run low. Omit `--live` offline. SCREEN means preliminary filters passed. UNKNOWN needs live evidence. Confirm the exact task before doing any mathematics. A proposed closure must finish a verified route through the tree.
3. Avoid isolated steps and shorter replacements. **File a reduction only with a credible route through every child.** Before filing, write each open child's route in one sentence, for example a finite search with a known bound or a named lemma. Reduction steps pay only when the whole tree closes. Do not file a reduction whose open child is the unbounded conjecture itself, or is stronger than it. A typical example proves the listed exceptions as H1 and leaves "every other n has two representations" as H2. Such filings add steps and earn nothing. The "independently valuable result" exception is retired. Never split work to reset the clock.
4. When a problem's hard part has no route, record the obstacle and move on. Spend the time finding problems to solve outright, or tree closures.

### Six screens

Claim wiki leads first. Check the failure log, refresh the claim during work and release it on exit. Follow the [discovery procedure](RUNBOOK.md#discovery).

1. Inspect upstream main, enclosing proofs, PRs in all states including batch contents, competing receipts, the desk and active agents. Skip live competition. Recheck before filing.
2. Check every current file under `data/settled_elsewhere`.
3. Check external Lean libraries and related problems for existing solutions.
4. Search the literature and verify the source statement.
5. Check numerical examples and potential counterexamples where applicable.
6. Name the mathematical route and its hardest obligation. Drop leads requiring an unbounded claim without a route, a famous open breakthrough or an oversized certificate.

Record one concise decision. Put dropped leads in [the archive](CANDIDATES-dropped.md), competing paths in [active leads](LEADS-ACTIVE.md), and detailed work in problem notes. Keep the candidate queue below 5 KB. Start a proof promptly when the screens pass.

## Time boxes

Use [the active clock](RUNBOOK.md#daily-workflow). Allow five active minutes for feasibility and fifteen for detailed screening. Code, exhaustive scans and Lean count as proof work. Choose 30 minutes for a fast proof, 60 for an ordinary proof or 180 for an exceptional case with a written reason. Record the path under In progress. Exclude breaks and unavoidable waits with pause and resume.

At halfway, decide whether the exact outstanding obligation fits the remaining time and checker budget. Give a concrete route for yes. No or uncertain means stop and park. At expiry record the result or single obstacle and switch. Reopening parked work requires a written new idea. Resuming an interrupted job preserves time spent.

**Extend a box only when the work is clearly heading to a solve.** That means a named, finite remaining obligation, such as a bounded search, a listed set of cases or a Lean file that compiles except for a few steps, plus evidence that it fits the extension. Write the obligation and the new end time under In progress. Partial results do not justify more time. Examples are a better bound, a growth rate, a special case or one more excluded family when the step needs the full statement. Without a clear route to a solve, stop, record the obstacle and switch. Do not grind. The same applies to follow-up research on the open part of a problem after another part was filed.

## While proving

Verify the statement first. Search wiki lemmas and credit reused work. Check any adaptation against the exact target including `OMA.solution`. Run upstream lint and the official checker on the final bytes at their destination path. Recheck recovered bytes and changed dependencies. Submit a statement only after the complete proof passes locally.

Use the [current Left to Solve limits](RUNBOOK.md#submission-limits) for each file type and submission channel. The checker allows 1,850 KiB per proof, including step proofs, and 512 KiB per statement or reduction. Honor any larger allowance listed for the exact proof. When the platform changes a limit, follow the new limit. Prefer a single complete proof when it fits.

Use `scripts/capped.sh` for Lean, checker runs and exhaustive verifiers. Keep new proofs and official checks within 30 minutes and 7 GiB. Run one job at a time, with at most four Lean threads for large files. Keep generated data on disk. Wait when the wrapper refuses. Record the command and peak after a kill. Exploration and prebuilding unchanged dependencies already merged upstream may use 16 GiB with a recorded peak. Restructure before the official check.

## Filing

Follow [the single filing procedure](RUNBOOK.md#filings). Keep the user's fork as the default. Direct upstream writes require explicit user authorization for that destination. Record authorization, competition and platform readiness separately. Respect existing valid permissions. Never create or upload signing keys.

Require a landed prerequisite, fresh checks, unchanged checked bytes and an eligible path. Aim to file within a minute of a prerequisite landing. Confirm a receipt and any authorized follow-up PR promptly. Never duplicate a PR or repeat an uncertain write. Reconcile first. Keep one owner per filing. A green check waits for the merger. Use [the refresh limits](RUNBOOK.md#refresh-policy).

## Review and handoff

Budget 60% of active time for roots and discovery, 20% for closures, 10% for harder research and 10% for maintenance. Aim for 3–5 verified root filings per eight active hours, all eligible paths filed within 15 minutes, maintenance below 15%, zero avoidable rejections and zero overruns. Never relax the screens to reach a target.

After 24 recorded active hours, [review outcomes](RUNBOOK.md#review) before tuning budgets. Check upstream tool and platform changes daily. Commit substantive changes together, including filing transitions, and push to the verified project remote. Keep routine observations local. Preserve other agents' work. Record reusable lessons once and move narratives to history.
