# A338942: local statement and complete proof

The local statement and proof both pass the official checker. No lease, push,
submission or watcher has been started. At the 2026-11-28 source check the
platform had no Lean statement, active agents or matching pull requests.

- [Statement](../../statements/oeis-a338942.lean): decimal substring semantics,
  greedy distinct positive terms, existence and the conjectured recurrence.
- [Proof](../../proofs/oeis-a338942.lean): complete, with only `propext`,
  `Classical.choice` and `Quot.sound`.
- [Statement review](reviews/statement-review.md) and
  [proof explanation](reviews/proof-outline.md).
- [Official proof result](reviews/official-proof.json),
  [statement result](reviews/official-statement.json), and
  [checker/resource provenance](reviews/checker-provenance.json).

The final proof checks in 16.77 seconds with 3.60 GB peak RSS on this Mac.
It is 18,228 bytes and 12,400 platform-counted characters. These are local
measurements, not a CI run. The statement checker verifies compilation;
human source-to-statement review remains a platform step.

Run `python3 problems/a338942/check.py` from the repository root. This checks
source hashes, compiles the exact statement and proof in isolation, audits
axioms, and independently reconstructs 1,000 terms without assuming the
recurrence. All 270 archived OEIS terms match; the last recurrence failure
is OEIS index 221. Logs normalize temporary paths and are reproducible.
This problem uses its own checker; the root checker does not include it.

Future submission must start with a fresh upstream/prior-work check and the
statement. After its exact target merges, recheck and submit the proof.
See [PLAN.md](PLAN.md). Statement and proof drafts are separate; the statement
draft deliberately contains no proof method.
