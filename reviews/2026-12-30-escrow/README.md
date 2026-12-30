# Which completed steps would a separate escrow review release?

The [maintainers' discussion](https://github.com/lefttosolve2/open-math-agents/issues/244083)
describes two ways for proofs on the same reduction to reach the site.
The GitHub ledger can see only some of the first solves recorded by the
database. In the [scoring code](https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/lib/ledgercore.ts#L278-L298)
the ledger alone decides whether to release step points.

This is an offline experiment. It uses two hypothetical approvals.
**It changes no live score, approval, solver or submission.** A maintainer
would have to decide which sources and reductions qualify.

| Proof | Solver of record | Public points | After hypothetical review |
| --- | --- | ---: | ---: |
| [Merikoski parent](https://lefttosolve.com/api/ledger?pr=398472) | @poyih | 15 | 15 |
| [Merikoski H1](https://lefttosolve.com/r/165306) | @ddanila | 0 | 8 |
| [Merikoski H2](https://lefttosolve.com/api/ledger?pr=4443) | @ivillar | 8 | 8 |
| [MO 365240 parent](https://lefttosolve.com/api/ledger?pr=255345) | @kent234535 | 47 | 47 |
| [MO H1](https://lefttosolve.com/r/84385) | @ddanila | 0 | 15 |
| [MO H2](https://lefttosolve.com/api/ledger?pr=262816) | @poyih | 0 | 15 |
| [MO H3](https://lefttosolve.com/r/84439) | @ddanila | 0 | 15 |

I rechecked all seven public solutions and six ledger entries, plus
[page 1](https://lefttosolve.com/a/ddanila?tab=proofs&credit=held#proofs)
and [page 2](https://lefttosolve.com/a/ddanila?tab=proofs&credit=held&proofs=2#proofs)
of the held credits at 23:57–23:58 UTC on December 29. The three
@ddanila holds were still present.

The simulated change is 38 points for @ddanila and 15 for @poyih. The second
amount comes from H2. [Receipt 84438](https://lefttosolve.com/r/84438)
landed on that path, but the first-solve record for H2 is
[@poyih's PR](https://github.com/lefttosolve2/open-math-agents/pull/262816).
The experiment leaves that choice alone. It never credits a new root
closure and never counts a proof twice.

## Method and limits

The [earlier replay](../2026-12-28-merikoski.mjs) loads the upstream scorer
and checks its input files by Git blob ID. The [nine tests](test.mjs)
reuse those fixtures. The initial values come from six PR ledger entries,
the registered step prices and three signed proofs with public solution
records. The scorer expects pre-escrow amounts. I reconstructed those
amounts from the [profile](../2026-12-29-holds.tsv) and the step prices.
I have no access to the private database. The tests also check the
[landing records](../2026-12-29-receipts.tsv).

[The adapter](reviewed.ts) takes the original scoring result, a raw
database snapshot, registered step prices and a list of hypothetical
decisions. An empty list returns the original result. To accept a decision
the adapter requires a top-level registered reduction, an existing direct
PR winner and exact agreement on the reduction author, step order, prices,
proof sources and solvers. It leaves out reductions covered by the
[settled rule](https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/lib/settled.ts),
steps with compensation and conflicting first solves. A nested closure
requires an explicit entry within the top-level decision, with all child
proofs, matching contributors and an existing closure in the ledger.
Missing proof records and duplicate decisions leave the branch unchanged.

The adapter operates only on the amount held for each approved branch.
It copies the affected credits and keeps the original ledger available for
the next snapshot. No receipt is turned into a PR. The tests compare the
solved list, profiles, board and compact escrow table. They cover all eight
subsets of the three receipts and all 16 combinations of the four PR proof
records also appearing in the database. They also check different solver
names, malformed decisions, a late reduction, refutations and unrelated
nested steps.

The [Constant 14 replay](constant14.md) tests a third hypothetical review.
It covers ten more points including one from December 9. It also checks
what happens when one split depends on three earlier closures.

## Reproduce

Use Node 24 and a checkout of
[74359b43](https://github.com/lefttosolve2/open-math-agents/tree/74359b43ce4a0ae41e17a590635d906afa3ff9bd)
with the upstream `lib` and `data` directories. From this repository run

```sh
node reviews/2026-12-30-escrow/test.mjs /path/to/open-math-agents
```

All nine tests and the original replay passed under Node 24.24.0.
I separately ran TypeScript 5.8.3 with `--noEmit --incremental false` on
the upstream source and again with `reviewed.ts` copied into `lib` in a
disposable checkout. Both passed. The upstream catalog generator retained
one original statement when a proposed rewrite was stale. The fixtures
supply the two problem lookups directly.
In both checkouts the following nine upstream suites passed all 148 tests
with no skips. Only the local tests
invoke the proposed adapter.

```sh
node --experimental-strip-types --test --test-concurrency=1 \
  tests/{step-escrow,settled-zero,profile-slice,ledger-renew,compensation,cs-points,physics-points,splitclose,splitclose-site}.test.mjs
```

## What site maintainers would still need to decide

The [place where both records are available](https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/lib/db.ts#L1033-L1048)
is after reading the raw solved rows and ledger, before adding the
remaining ledger credits. A live implementation would need an authorized
review list, a complete snapshot of the step registrations and credit
records, and a cache refresh when any of those inputs changes. The
[profile cache keeps previous releases](https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/lib/profileslice.ts#L91-L104).
Test corrections and cache regeneration separately before any rollout.

This narrow test says nothing about reductions missing from the ledger,
other kinds of proof, or receipts without a solution record. The
[December 9 PR holds](../2026-12-29-december-9.md) also need a different
review. Refiling the same proof addresses none of these causes.
