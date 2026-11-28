# A338942 plan

Authorized scope: publication, statement/proof submission and automatic monitoring;
user authorized proceeding without further approvals on 2026-11-28.

- [x] Archive OEIS entry, b-file, platform state, brief and rules with hashes.
- [x] Audit prior work; no proof found in the bounded searches recorded below.
- [x] Formulate the greedy sequence independently of the conjecture.
- [x] Prove existence, uniqueness, and recurrence for every greedy sequence.
- [x] Verify final files with official lint and checker; record resource use.
- [x] Check independent sequence generation, source fidelity and indexing.
- [x] Prepare separate statement/proof PR drafts without exposing the method
  in the statement draft.
- [x] Assess merging finite certificates: scratch source saves 185 counted
  characters (1.49%); retain the separately named, checked certificates.

Submission:

- [x] Recheck current upstream statement, competing PRs, active agents, rules,
  dependency/checker changes and prior work before submission. The desk returned unrelated problems for explicit requests;
  the documented direct route uses `Lease: none`, not a mismatched lease.
- [x] Submit the statement from fresh upstream main: PR #43167; remote bytes verified.
- [x] Start `scripts/watch_a338942_submission.py --run` for automatic proof submission.
  Guard tests and preflight pass. The watcher polls every 60 seconds for up to
  48 hours and stops on changed targets or dependency pins, existing proof, failed CI,
  rejection or uncertain submission.
- [x] Replace tool-hash stops with automatic checks using current official tools;
  19 guard tests pass, including changed tools and stale-verdict rejection.
- [ ] Once merged, compare the exact target and rerun the official proof check.
- [ ] Submit the proof promptly, and monitor CI and verdict.

No claim of upstream human approval or guaranteed novelty is made.
