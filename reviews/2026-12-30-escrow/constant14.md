# Why two Constant 14 proofs still show zero

At 01:19 UTC on December 30 the profile showed **ten points on hold**
for two proofs on the 748-state problem. All nine steps needed along
[the first reduction](https://lefttosolve.com/api/ledger?pr=30151)
have public proof records. The GitHub ledger alone lacks one, H3.

| Entry | Source | Awarded | Held |
| --- | --- | ---: | ---: |
| [Deepest H1](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H1.R1.H1.R1.H1.R1.H1) | [@ddanila, PR 236847](https://lefttosolve.com/api/ledger?pr=236847), December 9 | 0 | 1 |
| [R1.H3](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H3) | [@ddanila, signed receipt 173410](https://lefttosolve.com/r/173410), December 29 | 0 | 9 |
| [Root](https://lefttosolve.com/api/problems/Constant14.c14_le_748) | [@GusEllerm, PR 404334](https://github.com/lefttosolve2/open-math-agents/pull/404334), December 29 | 21 | 0 |

I matched all 66 rows of the [earlier inventory](../2026-12-29-holds.tsv)
by problem, date and amount across nine pages. [H3](https://lefttosolve.com/a/ddanila?tab=proofs&credit=held#proofs)
was the only addition. The [older point](https://lefttosolve.com/a/ddanila?proofs=3&tab=proofs&credit=held#proofs)
is already included in the 25 holds worth 64 points dated December 9.
The new total is **67 holds worth 410 points**. The profile also showed
93 paid entries. With the [other three holds](README.md) there are now
five entries worth **48 points** on three routes where each required
step has a public solution. None of those 48 points has been awarded.

## What the public code does

The [root PR](https://lefttosolve.com/api/ledger?pr=404334) was already
in the ledger when [H3 landed](https://github.com/lefttosolve2/open-math-agents/commit/e2463dc2f02f4d559ec544215d57a6246d7fa82e)
at 22:29:47 UTC on December 29. The site recorded H3 at 22:45:56.
These files prove different statements. H3 proves the exact size and
independence conditions in R1. The root asks for an upper bound.

1. The [ledger](https://github.com/lefttosolve2/open-math-agents/blob/d4b042fb41ab91660dc63b6d48f07527d636073b/lib/ledgercore.ts#L254-L275)
   already recognizes three nested closures under H1, from
   [PR 66642](https://lefttosolve.com/api/ledger?pr=66642),
   [PR 41494](https://lefttosolve.com/api/ledger?pr=41494) and
   [PR 36183](https://lefttosolve.com/api/ledger?pr=36183). Those closures
   and six proof steps account for the nine required records.
2. [Escrow](https://github.com/lefttosolve2/open-math-agents/blob/d4b042fb41ab91660dc63b6d48f07527d636073b/lib/ledgercore.ts#L278-L298)
   looks up each first proof in that ledger. The signed H3 proof is in
   [the public solution list](https://lefttosolve.com/api/solved) but
   absent from the ledger's first proofs. R1 stays on hold and so do
   all three reductions below H1.
3. [The combined calculation](https://github.com/lefttosolve2/open-math-agents/blob/d4b042fb41ab91660dc63b6d48f07527d636073b/lib/splitclose.ts#L50-L69)
   skips targets that already have a solution. Allowing every new
   closure in that calculation leaves the root and all four holds unchanged.

## Offline test

The [fixture](constant14.json) includes the root properties, 16 relevant
[PR ledger entries](https://lefttosolve.com/api/ledger?pr=30151), eleven
registered step prices and eleven public solutions. I checked the problem
and ledger APIs on December 30 between 01:18 and 01:22 UTC against the
00:40 UTC solution list. Both local proof files match the Git blobs in
[upstream main](https://github.com/lefttosolve2/open-math-agents/tree/d4b042fb41ab91660dc63b6d48f07527d636073b).
The receipt also matches the [submitted hash](https://lefttosolve.com/api/submissions/d18b2c381656d6ea00da4d80).

The site publishes amounts after applying holds. The tests reconstruct
the two original receipt amounts from step prices, and any overlapping
PR amounts from the ledger. They cover all 512 subsets of the nine PR
records that might also appear in the database. The actual private
database contents and the deployed version are unknown.

* In every case the unmodified calculation reproduces the public totals.
* Adding a fictitious PR for H3 as a control releases the four reductions
  but creates an extra zero-point profile entry. No such PR was filed.
* A [separate hypothetical review](reviewed.ts) names the four reductions,
  verifies each existing closure, author, contributor list, price and
  proof source, and releases only those reductions. Profiles, board totals,
  solution rows and the compact escrow table agree. No solver changes,
  no new closure appears and the same decision has no further effect.
  The simulated change is 10 for @ddanila, 3 for @Narden91 and 1 for
  @AmitPinchasi. @GusEllerm retains all 21 root points.
* The unused split under H3 still lacks [its own H1](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H3.R1.H1).
  [Its H2](https://lefttosolve.com/r/18988) stays at zero. Proving H3
  directly does not supply that stronger statement.

Use Node 24 and the [pinned checkout](https://github.com/lefttosolve2/open-math-agents/tree/d4b042fb41ab91660dc63b6d48f07527d636073b).
The eleven scoring inputs match the [earlier replay](README.md#reproduce).
The script checks their hashes and verifies both local proof blobs.

```sh
node reviews/2026-12-30-escrow/constant14.mjs /path/to/open-math-agents
```

All six tests passed. The nine earlier tests, the upstream type check and
all 148 upstream tests in the nine [suites](README.md#reproduce) also passed.
Site maintainers decide whether H3 and the existing closures qualify.
This test neither authorizes a release nor changes any site data.
