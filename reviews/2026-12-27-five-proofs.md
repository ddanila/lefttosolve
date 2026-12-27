# Five submissions with positive point values

On December 27 at 21:02 UTC, all 23 receipts were queued. The
[scoring rules](https://lefttosolve.com/join.txt) hold a step's points
until its entire tree closes. The values below come from the five
step briefs at the time of selection. The site determines actual credit
after acceptance.

| Final step | Listed points | On main before filing | Proofs sent | Reductions sent | Live submission |
| --- | ---: | ---: | ---: | ---: | --- |
| [Erdős 5, one-eighth measure](../problems/erdos5/README.md#the-one-eighth-measure-bound) | 8 | 2 | 4 | 1 | [#159421–159425](https://lefttosolve.com/api/submissions/9f2035bad0c61863224791f7) |
| [Constant 14, 748 states](../problems/constant14/README.md#upper-bound-748) | 5 | 4 | 4 | 1 | [#159522–159526](https://lefttosolve.com/api/submissions/7f9062d645603e8e3ed6f91b) |
| [Constant 14, 432 states](../problems/constant14/README.md#upper-bound-432) | 9 | 7 | 5 | 2 | [#159670–159676](https://lefttosolve.com/api/submissions/a655f898f4b3a586cf819cab) |
| [Constant 14, 229 states](../problems/constant14/README.md#upper-bound-229) | 22 | 6 | 4 | 1 | [#159770–159774](https://lefttosolve.com/api/submissions/b76d7c87c4d503db30ac504d) |
| [Uniform abc bound](../problems/abc-uniform/README.md) | 36 | 22 | 1 | 0 | [#160964](https://lefttosolve.com/api/submissions/92f76a422eabe6a796573fc0) |
| **Total** | **80** | **41** | **18** | **5** | **23 receipts** |

Each row counts one distinct original problem. The three Constant 14
bounds have separate statements and share the same machine construction.
The 229-state proof also compresses the decoder. The abc proof formalizes
the final implication of a known result.

## Merge status at 22:32 UTC on December 27

The [432-state padding reduction](https://github.com/lefttosolve2/open-math-agents/blob/3da3a6d4c124073ab033967d4c32d1841f022868/reductions/Constant14.c14_le_432.R1.H3.R2.lean)
landed on December 27 at 21:24:46 UTC. [Receipt #159676](https://lefttosolve.com/r/159676),
the checked local file and [main](https://github.com/lefttosolve2/open-math-agents/tree/1cafba40154088cad4fbfa5c0f6d4a8e1fc2312b) all matched
Git blob `8cb0332a3f9663eae7d42860624cb4431b9f2cd1`.
The five routes now have 42 of 64 files on main. The 22 remaining
files are queued. No route has landed in full yet.

## What the proof files could earn

The [ledger calculation](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/lib/ledgercore.ts#L208-L252)
uses a registered step's own price. For an eligible new split it divides
the target price by the number of children, rounds down and assigns at
least one point to each child. Applying that rule to the submitted files
gives the following estimates if every proof is first and eligible and
the site releases all five trees.

| Target | Calculation for our proof files | Proof points | Separate closure points |
| --- | --- | ---: | ---: |
| Erdős 5 | Four proofs at 2 each | 8 | 1 |
| 748 states | Four proofs at 1 each | 4 | 1 |
| 432 states | One proof at 4 and four at 1 | 8 | 2 |
| 229 states | Four proofs at 5 each | 20 | 2 |
| Uniform abc | Ten successive two-way splits below the registered 36-point step | 1 | 0 |
| **Conditional total** | **18 proofs** | **41** | **6** |

The last column counts only our five new reductions. The [closing rule](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/lib/ledgercore.ts#L257-L296)
credits the reduction's author if that route closes its target first.
The [site's actual registrations](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/app/api/verdict/route.ts#L189-L214)
take precedence. These estimates do not count as earned points.

## Coverage check

Starting at each root, follow the selected reduction through every
hypothesis until reaching a proof. The five routes need 64 files in
total. We matched 41 Git blobs on [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/48072e553d46a91cebef283ffc7fa016d617164c).
The remaining 23 files passed the official checker at their intended
paths. Each receipt matched the account, path, Git blob and SHA-256.
None of those 23 paths was yet on that commit. Every required
hypothesis is covered if the submissions land.

The [separate single-file A308247 proof](../problems/a308247/README.md#filing)
is excluded. A competing split appeared while the proof was being checked.

To check all 23 receipts and their public proof credits again, run
`python3 scripts/check_receipts.py 159421 159522 159670 159770 160964`.
Each receipt selects its whole submission.

## When credit can appear

At 21:13 UTC none of the five roots appeared in either statement review
list. The first four submissions include new reductions, so the resulting
proofs can land before credit appears. The [48-hour rule](2026-12-27-sent.md#why-a-merged-proof-can-be-absent-from-the-profile)
starts at the addition of the new prerequisite. Step points also depend
on closure of the complete tree. [Issue #244083](https://github.com/lefttosolve2/open-math-agents/issues/244083#issuecomment-7866506715)
documents a separate risk when some files in a complete tree have yet
to reach the credit ledger.

The [Erdős 5 sibling](https://lefttosolve.com/api/problems/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H2)
has a recorded solution from [PR #4324](https://github.com/lefttosolve2/open-math-agents/pull/4324) even though
its step flag says `solved: false`. Check the solution record as well
as that flag.

For abc, the [first H1](https://lefttosolve.com/r/149173) landed at 19:51 UTC on
December 26. The [parent reduction](https://github.com/lefttosolve2/open-math-agents/commit/99102eb8de01c04709013fe3ad023344d5aaae98)
landed at 18:59 UTC that day. Its standard hold runs until December 28
at 18:59 UTC. The final H2 had no registration date when we submitted.
The [site's fallback](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/lib/stepinfo.ts#L110-L134)
shows the [nearest recorded ancestor's price](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/lib/stepinfo.ts#L56-L64)
in this case. The 36 points shown in its brief are provisional. The site
uses the [registered step value](https://github.com/lefttosolve2/open-math-agents/blob/48072e553d46a91cebef283ffc7fa016d617164c/app/api/verdict/route.ts#L189-L214)
when assigning credit. Subdividing a task also changes what individual
proofs can earn. The total above describes the briefs at selection time.
