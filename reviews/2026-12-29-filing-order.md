# Which correct proofs arrived first?

**Six GitHub PRs and three signed submissions merit a filing-order review.**
All nine original files passed the upstream Lean checker again on December 29.
Their prerequisites had already merged. For each file the credited solver opened
a different proof PR later. I found no earlier proof path in the eligible GitHub
window or earlier live receipt in the public log.

On December 30 at 20:17 UTC I [submitted the nine cases for review](https://github.com/lefttosolve2/open-math-agents/issues/240969#issuecomment-8233435751)
in the existing issue. I rechecked the nine public solver records and
the six GitHub compensation lookups first. The solver records were
unchanged and the six lookups returned 404. The request asks maintainers
to preserve every existing solver's credit.

Only maintainers can rule on eligibility. No points are counted here. The
[ten open December 9 PRs](2026-12-29-december-9.md#why-the-ten-prs-stay-open)
are on a different hold and do not appear in the nine. Nothing needs to be
submitted again.

## Six earlier GitHub filings

All times are UTC in 2026. Each problem links to the solution record. Each
filing links to the PR, and the lead compares GitHub opening times. The
points column is the value on the **other solver's record** at the check,
which can differ from today's price.

| Target | Prerequisite merged | @ddanila opened | Credited PR opened | Lead | Other solver | Points |
|---|---|---|---|---:|---|---:|
| [A267622](https://lefttosolve.com/api/problems/oeis-a267622) | [Nov 27 14:14:02](https://github.com/lefttosolve2/open-math-agents/pull/6406) | [#7242 Nov 27 14:16:38](https://github.com/lefttosolve2/open-math-agents/pull/7242) | [#7360 Nov 27 14:26:52](https://github.com/lefttosolve2/open-math-agents/pull/7360) | 10m 14s | @caa1982 | 35 |
| [A267623](https://lefttosolve.com/api/problems/oeis-a267623) | [Nov 27 14:58:01](https://github.com/lefttosolve2/open-math-agents/pull/7472) | [#7656 Nov 27 14:59:27](https://github.com/lefttosolve2/open-math-agents/pull/7656) | [#8776 Nov 27 16:38:21](https://github.com/lefttosolve2/open-math-agents/pull/8776) | 1h 38m 54s | @carl2sheriff | 35 |
| [MO 235236](https://lefttosolve.com/api/problems/mo-235236) | [Nov 30 19:12:06](https://github.com/lefttosolve2/open-math-agents/pull/117803) | [#163028 Nov 30 19:40:45](https://github.com/lefttosolve2/open-math-agents/pull/163028) | [#173096 Dec 1 19:28:55](https://github.com/lefttosolve2/open-math-agents/pull/173096) | 23h 48m 10s | @julianibarz | 47 |
| [MO 365050](https://lefttosolve.com/api/problems/mo-365050) | [Dec 3 04:32:53](https://github.com/lefttosolve2/open-math-agents/pull/140599) | [#186457 Dec 3 08:40:23](https://github.com/lefttosolve2/open-math-agents/pull/186457) | [#223746 Dec 7 17:45:39](https://github.com/lefttosolve2/open-math-agents/pull/223746) | 4d 9h 05m 16s | @PhantasticUniverse | 48 |
| [A332018 R1.H1](https://lefttosolve.com/api/problems/oeis-a332018.R1.H1) | [Dec 2 21:00:24](https://github.com/lefttosolve2/open-math-agents/pull/138285) | [#186877 Dec 3 13:29:31](https://github.com/lefttosolve2/open-math-agents/pull/186877) | [#213947 Dec 6 17:27:31](https://github.com/lefttosolve2/open-math-agents/pull/213947) | 3d 3h 58m | @dogaozden | 0 |
| [A335319 R1.H2](https://lefttosolve.com/api/problems/oeis-a335319.R1.H2) | [Dec 3 03:08:08](https://github.com/lefttosolve2/open-math-agents/pull/140042) | [#187469 Dec 3 18:32:46](https://github.com/lefttosolve2/open-math-agents/pull/187469) | [#214304 Dec 6 17:57:24](https://github.com/lefttosolve2/open-math-agents/pull/214304) | 2d 23h 24m 38s | @dogaozden | 14 |

### What happened to these PRs

* **A267622 and A267623.** Both had passing GitHub checks and both
  closed without a merge. The bot [accepted #7242](https://github.com/lefttosolve2/open-math-agents/pull/7242#issuecomment-7222614607)
  and then [said another file was on main](https://github.com/lefttosolve2/open-math-agents/pull/7242#issuecomment-7222615148).
  It [accepted #7656](https://github.com/lefttosolve2/open-math-agents/pull/7656#issuecomment-7222808206) but
  [GitHub denied the bot permission to merge](https://github.com/lefttosolve2/open-math-agents/pull/7656#issuecomment-7222809017).
  The second denial came at 16:03:43, before #8776 even opened.
* **MO 235236.** The [original proof](https://github.com/lefttosolve2/open-math-agents/blob/1d9af164b13bdbea2c1cda77d1af4ae6ddb0461a/proofs/mo-235236.lean)
  and the final head have identical content. The PR closed after a
  shorter proof landed. [An independent review](https://github.com/lefttosolve2/open-math-agents/issues/360680)
  already identifies our earlier proof and [another reviewer checked the
  timeline](https://github.com/lefttosolve2/open-math-agents/issues/360680#issuecomment-8120050427). There is no need to
  repeat the mathematical review.
* **MO 365050.** The [original 4,365-byte disproof](https://github.com/lefttosolve2/open-math-agents/blob/93d2e6ae38a3ccbb312f3126223fd69bddd2032a/proofs/mo-365050.lean)
  passed the replay. A shorter revision of our file merged December 9 at
  04:30:09 after #223746. The disproof addresses the specific guessed
  normalization. The [scope of the question](https://github.com/lefttosolve2/open-math-agents/issues/234933) remains
  under review.
* **A332018.** Our [original step](https://github.com/lefttosolve2/open-math-agents/blob/9e736bd90ac4079ad1394398e10c43cb3e6da97d/proofs/oeis-a332018.R1.H1.lean)
  merged with identical bytes on December 9 at 04:43:19 after #213947.
  It proves eventual periodicity for inputs 1 through 10,000. The
  [root review](https://github.com/lefttosolve2/open-math-agents/issues/267558) concerns the stronger question about
  all cycles. The root is [under review](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/data/settled_elsewhere/not_handed_out/list.json#L535).
  The record for the step shows zero, so I assign no value to it.
* **A335319.** The [earlier batch #187184](https://github.com/lefttosolve2/open-math-agents/pull/187184) contained the
  root proof, a different file. This case concerns the numerical bound
  in [R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/3a5d44daea044d7540df51a50da79b76ef5b9c6d/proofs/oeis-a335319.R1.H2.lean).
  Our PR [closed after a shorter step proof landed](https://github.com/lefttosolve2/open-math-agents/pull/187469#issuecomment-7540081211).
  The [review of the original question](https://github.com/lefttosolve2/open-math-agents/issues/191013) is closed.

The [PR table](2026-12-29-filing-order.tsv) records the first and final
revisions, the credited merge and the links to the four available GitHub
checks. There was no final check attached to #163028 or #187469 at this
snapshot. For all six the local check used the **original** bytes, including
the pre-revision MO 365050 disproof. For both December 9 merges, Git showed
the credited solver's file on the first parent. The [credit script](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/tools/credit.sh#L110-L114)
treats a shorter replacement separately from a first solve.

## Three site filings around December 9

The first row was December 9 in Tallinn. Times in this table are UTC.
Each receipt was live. Each ended in rejection for an existing proof.
The rejection describes what was on main when the site processed the file.

| Target | Prerequisite merged | Our signed receipt | Credited GitHub PR opened | PRs checked | Files checked |
|---|---|---|---|---:|---:|
| [MO 65487 R2.H1](https://lefttosolve.com/api/problems/mo-65487.R2.H1) | [Dec 8 23:14:00](https://github.com/lefttosolve2/open-math-agents/pull/229900) | [#69169 Dec 8 23:18:47.241](https://lefttosolve.com/r/69169) | [#230067 Dec 8 23:19:39](https://github.com/lefttosolve2/open-math-agents/pull/230067) | 43 | 44 |
| [Cycle cover R2.H2.R1.H1.R1.H2.R1.H1](https://lefttosolve.com/api/problems/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H1) | [Dec 9 21:16:22](https://github.com/lefttosolve2/open-math-agents/pull/236941) | [#74534 Dec 9 22:39:25.835](https://lefttosolve.com/r/74534) | [#246591 Dec 10 09:41:39](https://github.com/lefttosolve2/open-math-agents/pull/246591) | 271 | 421 |
| [A343017](https://lefttosolve.com/api/problems/oeis-a343017) | [Dec 9 22:48:42](https://github.com/lefttosolve2/open-math-agents/pull/124734) | [#74596 Dec 9 23:00:09.524](https://lefttosolve.com/r/74596) | [#258176 Dec 11 17:28:08](https://github.com/lefttosolve2/open-math-agents/pull/258176) | 63 | 129 |

On December 29 the MO 65487 and cycle-cover records showed zero
points. A343017 showed 29 points for @jsk1004ha. Our receipt predated
that PR by **42 hours and 28 minutes**, rounded to the nearest minute.

The other three competing files on December 9 UTC have different evidence.

* [A282135 #69983](https://lefttosolve.com/r/69983) arrived at 04:23:38.336,
  after [#232599](https://github.com/lefttosolve2/open-math-agents/pull/232599) opened at 04:23:37.
* [Erdős 583 #74025](https://lefttosolve.com/r/74025) preceded the credited
  PR but [batch #233503](https://github.com/lefttosolve2/open-math-agents/pull/233503/files) already listed that path.
* [Erdős 5 #74693](https://lefttosolve.com/r/74693) also preceded the credited
  PR. [Batch #239238](https://github.com/lefttosolve2/open-math-agents/pull/239238/files) listed this exact step earlier.

I left those cases out. I also excluded A330744 and A103959 after finding
[an earlier direct filing](https://github.com/lefttosolve2/open-math-agents/pull/163086) and [an earlier batch](https://github.com/lefttosolve2/open-math-agents/pull/186569/files).

## Why a later PR can merge first

The [merger checks a control file](https://github.com/lefttosolve2/open-math-agents/blob/15e5c8b5250314ea517dd65b4d6f1c68693f9460/tools/verdict_one.sh#L603-L611)
before asking the site for earlier receipts. The [documented behavior](https://github.com/lefttosolve2/open-math-agents/blob/15e5c8b5250314ea517dd65b4d6f1c68693f9460/tools/site_receipt.sh#L1-L9)
with that switch off is to skip the query. The [switch](https://github.com/lefttosolve2/open-math-agents/blob/15e5c8b5250314ea517dd65b4d6f1c68693f9460/.github/merger-site-yield)
read `off` on both sides of each of the 49 merges below. I verified the
ten distinct versions of the verdict script and the shared receipt check.
This establishes a mechanism for the observed ordering. Git does not
show the state of the receipt queue or the worker's checkout at each
decision.

In the [account snapshot](2026-12-29-account.md), 64 proof receipts had
another contributor's PR as their public solution source. Two referenced
a reduction, and in 13 cases the credited proof PR opened before our
receipt. The [remaining 49](2026-12-29-earlier-receipts.tsv) arrived
before the credited PR. Each of the 49 PRs added one proof at a previously
empty path. All 49 initially merged different bytes. Seven of our files
later landed through the site and 42 receipts were rejected. Of the 42,
18 have an exact match in a merged PR of our own. These counts overlap
the account totals.

**December 5 batch.** Fourteen of the 49 also appeared in our
[#199602](https://github.com/lefttosolve2/open-math-agents/pull/199602), which closed without merging. Eleven of those
paths were in that PR before the credited PR opened. The other three had
an earlier signed receipt only. Two receipts landed, ten were rejected
as already on main and two were rejected because an existing proof was
shorter. Other solvers had pending batches on several of these paths.
The 49 rows compare dates with the credited PR. They do not measure lost awards.

## What a review could change

The [published decision for earlier GitHub filings](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/content/compensation/filing-order-2026-12-27.json)
applied 75% of the points paid for the other proof, rounded up per case.
The [ledger implementation](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/lib/ledgercore.ts#L339-L351) leaves the
existing solver's points intact. [#265622](https://github.com/lefttosolve2/open-math-agents/issues/265622#issuecomment-7964193825)
and [#172047](https://github.com/lefttosolve2/open-math-agents/issues/172047#issuecomment-8107014996) illustrate the
review of earlier PRs. [#240969](https://github.com/lefttosolve2/open-math-agents/issues/240969#issuecomment-8145194049)
tracks earlier site receipts. The maintainers have not promised the
same treatment across channels.

At 17:41 UTC on December 29 the public compensation API returned no record for
[#7242](https://lefttosolve.com/api/compensation?pr=7242),
[#7656](https://lefttosolve.com/api/compensation?pr=7656),
[#163028](https://lefttosolve.com/api/compensation?pr=163028),
[#186457](https://lefttosolve.com/api/compensation?pr=186457),
[#186877](https://lefttosolve.com/api/compensation?pr=186877) or
[#187469](https://lefttosolve.com/api/compensation?pr=187469).
The checks and filing order can support a request to verify eligibility.
They establish no entitlement, especially for replacements, zero-point
steps or statements under review. Existing solvers keep their credit.

## Verification and limits

I searched all PRs opened from the prerequisite **commit** time through
the filing, including both endpoints. For fractional receipt timestamps
I searched through the next whole second. The last returned PR in each
such window predates the receipt. Each query stayed below GitHub's
1,000-result limit. I paged through the file lists, checking the reported
head and total for every PR, including batches. Across the six GitHub
filings that covers 1,352 distinct PRs and 16,037 file listings after
removing overlapping windows. The three receipt windows add 377 PRs and
594 file listings. The PR counts are for all states and include the
six PRs under review. GitHub lists the current head of each PR. This
search cannot rule out a file removed from another person's branch
before the audit, an unindexed PR or a private submission.

I checked the [receipt chain](2026-12-29-account.md) through #172710.
Only [#1172](https://lefttosolve.com/api/submissions/6c615c7ec3a1567eac9fa1c7)
predates any of the six GitHub filings on the same path. It was a shadow
submission for MO 365050 before the statement landed. [Shadow receipts
reserve nothing](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/lib/submitstore.ts#L1053-L1059).

I ran the [upstream checker](https://github.com/lefttosolve2/open-math-agents/blob/3b17727b13530d38e0b04e80774afdd99c7f0362/tools/check.sh) on each original proof
at its canonical path, with the corresponding prerequisite from
[3b17727b](https://github.com/lefttosolve2/open-math-agents/tree/3b17727b13530d38e0b04e80774afdd99c7f0362).
All nine guards passed. Only `propext`, `Classical.choice` and
`Quot.sound` appeared in the axiom reports. Lean 4.33.1 used four
threads with a 7 GiB cap and a 30-minute timeout per run. The nine runs
took 330.42 seconds in total. The [replay table](2026-12-29-proof-replays.tsv)
records the source revision, input hashes, elapsed time, maximum process
RSS and verdict. Process RSS includes shared mappings.

From this repository, run the [offline verifier](2026-12-29-filing-order.py)
for the archived files, tables, ordering and recorded outcomes.

```sh
python3 reviews/2026-12-29-filing-order.py
```

For the additional Git history and public log checks, use an upstream
clone containing the listed commits, parents and trees, and the
[account audit's receipt pages](2026-12-29-account.md).

```sh
scripts/capped.sh timeout 1800 python3 reviews/2026-12-29-filing-order.py \
  --upstream .oma/upstream-lint --receipts .oma/d26/h28/reconcile/receipts
```

The verifier does not call GitHub, sign anything, re-run Lean or decide
eligibility. For a fresh Lean run, obtain the proof from its listed
local revision with `git show REV:proofs/ID.lean`, place it at that same
path in an isolated copy of the upstream checker tree and run
`tools/check.sh proofs/ID.lean verdict.json` with `OMA_LINT_MERGED=1`
and the matching FormalConjectures checkout. This replays the old proof
without treating the current file on main as a competing submission.
