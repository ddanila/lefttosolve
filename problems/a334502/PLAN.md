# A334502 local plan

Scope: A334502 publication and automatic step submission authorized on 2026-11-28.
The A334503 port was subsequently dropped after competing green proof #38245.

- [x] Archive the merged statement, agent brief, OEIS entry and b-file.
- [x] Initial prior-work and statement audit, with limits recorded.
- [x] Reproduce terms and prove the exceptional widths and generating function.
- [x] Prove BitVec neighbour bridge, cellwise induction and minimality.
- [x] Discover and symbolically validate a cell model; rerun the formerly failing residue.
- [x] Measure compact models; reject the oversized single-file route and inexact segment learner.
- [x] Split into four platform hypotheses by width modulo four.
- [x] Prove seed, recurrence, wraparound, return and inequality for every width ≥14.
- [x] Pass platform lint and official checker locally for reduction and all four steps.
- [x] Package reproducible generation, resource records and local submission drafts.
- [x] Complete isolated composition audit against the exact target (standard axioms only).

## Submission and monitoring

- [x] Recheck upstream statement hash, competing proofs and prior work.
  Statement unchanged; competing full proof #38140 merged at 20:34 UTC.
- [x] Confirm R1 is available.
- [x] Recheck reduction with current platform checker; unchanged dependencies and target.
- [x] Submit reduction as PR #38651 and verify the uploaded bytes.
- [x] Start `scripts/watch_a334502_submission.py --run` (48-hour window).
- [x] Confirm reduction #38651 merged at 20:46 UTC, byte-identical to local R1.
- [x] Correct the parent-proof stop: merged reduction steps remain separate targets.
- [x] Submit the four prepared steps from current upstream main: H1 #42854,
  H2 #42927, H3 #42988, H4 #43068. Fresh official checks and uploaded-byte checks pass.
- [ ] Monitor CI and merger verdicts, especially H2 memory: its 5.68 GB peak
  is measured on macOS only. H2 now passes CI; no exact runner peak is recorded.
  H1 is also green; H3/H4 are running in the saved submission snapshot.

A334503 is dropped; its proof was not ported.
