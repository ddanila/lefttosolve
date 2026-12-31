# Five submissions with positive point values

**All five routes are complete.** The last [halting proof](https://lefttosolve.com/r/159671)
landed at 07:04:53 UTC on December 28. All 23 submitted files and
41 supporting files matched [main](https://github.com/lefttosolve2/open-math-agents/tree/29ba012653490190ea8b0500689ea2e86c7cc4ae).
The [December 31 credit check](#ten-steps-with-posted-awards)
found no public solution records yet for these submissions.
[Ten other proof steps](#ten-steps-with-posted-awards) have earned 38 points.
[Eight of the ten awards](2026-12-31-credit.md) came 84–90 hours after
their immediate reductions reached 48 hours.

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

## Merge status at 07:30 UTC on December 28

At [this upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/29ba012653490190ea8b0500689ea2e86c7cc4ae), 23 of the 23 submitted
files matched their checked Git blobs. Including the 41 earlier files,
64 of 64 files are on main. We verified **5 of 5 complete proof trees**.
The [credit rules](#when-credit-can-appear) apply separately.

| Target | Our files on main | All required files on main | Outstanding receipts |
| --- | ---: | ---: | --- |
| Erdős 5 | 5/5 | 7/7 | None |
| 748 states | 5/5 | 9/9 | None |
| 432 states | 7/7 | 14/14 | None |
| 229 states | 5/5 | 11/11 | None |
| Uniform abc | 1/1 | 23/23 | None |

### Public credit at 16:44 UTC on December 28

The [public solutions list](https://lefttosolve.com/api/solved) contained
no new proof or closure record for our 23 receipts. It covered all eleven
earlier proof files needed by Erdős 5 and the three Constant 14 trees.
It listed none of the eleven earlier proof files needed by the abc route.
We checked the proof paths and the target of each reduction separately.
A [reported issue with held points](https://github.com/lefttosolve2/open-math-agents/issues/244083#issuecomment-8134737372)
can also delay credit after all steps are on main.

At 14:40 UTC on December 29 the public list contained 106,171 distinct
IDs. There were still no entries for the 23 receipts. I rechecked the
receipt digests and verified those files on [main at 14:51](https://github.com/lefttosolve2/open-math-agents/tree/5974bd7c2c7c69f43c7e4da470f44b390d326e10).
The [account audit](2026-12-29-account.md#credit-processing-in-the-github-logs)
shows how the site processes delayed credits.

### First complete route

The [reduction](https://github.com/lefttosolve2/open-math-agents/blob/cf037e5d61fa1ad946fc98f40a1bee190bb253f6/reductions/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R3.lean) landed on December 27 at 22:58:34 UTC.
The [four proofs](https://github.com/lefttosolve2/open-math-agents/commit/82a7dd65c4ce056531a916d29aba25e0116575c2) landed on December 28 at 00:04:44 UTC.
The [full batch](https://lefttosolve.com/api/submissions/9f2035bad0c61863224791f7) and two earlier
files now give a complete route to the one-eighth measure bound on
[main](https://github.com/lefttosolve2/open-math-agents/tree/f5da485cb74f7b85743f6dda4e8c486579d6d649). The [step list](https://lefttosolve.com/api/problems/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure)
listed all four new steps at two points each. At 00:33 UTC on
December 28 the site had no solution record for those receipts.
The default 48-hour hold ends on December 29 at 22:58:34 UTC.

At 05:14 UTC on December 28, [PR #391472](https://github.com/lefttosolve2/open-math-agents/pull/391472)
merged a direct version of this route. Its
[credits](https://github.com/lefttosolve2/open-math-agents/blob/ac5e799bfa53de6ec37a5835645ba5dafb9608ca/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.lean#L1-L21)
name our four proofs and reduction. At 05:29 UTC the site recorded
the 15-point root for @poyih and showed our four two-point steps
as uncredited. The site determines whether their separate credit clears.

### 748-state bound

The [four supporting proofs](https://github.com/lefttosolve2/open-math-agents/commit/5b5bc5bb068673fb2262ef15362233c06bb027f1) in [#159522](https://lefttosolve.com/r/159522) through [#159525](https://lefttosolve.com/r/159525)
landed on December 28 at 00:50:00 UTC. All nine required files matched
[main](https://github.com/lefttosolve2/open-math-agents/tree/8fda8186fce3152d56563fd438794b18d5cfba97), including the earlier reduction [#159526](https://lefttosolve.com/r/159526).
The [site](https://lefttosolve.com/api/problems/Constant14.c14_le_748) lists each new step at one point.
The default credit hold runs until December 30 at 00:04:44 UTC.

### Uniform abc bound

The [direct proof](https://github.com/lefttosolve2/open-math-agents/blob/a811cd515f40e2ff9d909699714d31fb4ada21c8/proofs/ABC.abc.variants.lt_constant_mul.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) in [#160964](https://lefttosolve.com/r/160964) landed on December 28 at 01:38:08 UTC.
It completes a route with eleven earlier reductions and eleven earlier proofs.
All 23 files matched [main](https://github.com/lefttosolve2/open-math-agents/tree/8fda8186fce3152d56563fd438794b18d5cfba97). The immediate [parent](https://github.com/lefttosolve2/open-math-agents/commit/70a7338574a52c487a74aad3972dce6fa2c4476d)
in [#149187](https://lefttosolve.com/r/149187) landed on December 27 at 04:57:35 UTC. Its default hold
ends on December 29 at 04:57:35 UTC. At 02:34 UTC on December 28,
the [step](https://lefttosolve.com/api/problems/ABC.abc.variants.lt_constant_mul.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2) still showed the inherited price of
36 and an empty registration date. The last ten splits have yet to
appear in the site's step list.

### 229-state bound

The [reduction](https://github.com/lefttosolve2/open-math-agents/blob/13cb53ac6166ad9ea949e45cd9330859d65b42b0/reductions/Constant14.c14_upper_bound_improved.R1.H2.R1.lean) in [#159774](https://lefttosolve.com/r/159774) landed on December 28 at 03:13:11 UTC.
The [four proofs](https://github.com/lefttosolve2/open-math-agents/commit/dc998baca0140e07212e5d8870eeec57b6ef00c8) in [#159770](https://lefttosolve.com/r/159770) through [#159773](https://lefttosolve.com/r/159773) landed on December 28 at 03:24:30 UTC.
All eleven files in this route matched [main](https://github.com/lefttosolve2/open-math-agents/tree/c88784b167b57a9162c5b34780922ee3c161a45c).
The [site](https://lefttosolve.com/api/problems/Constant14.c14_upper_bound_improved) lists
all four new steps at five points each. The default credit hold ends
on December 30 at 03:13:11 UTC.

### 432-state bound

The [padding proof and nested reduction](https://github.com/lefttosolve2/open-math-agents/commit/81bc3a42feb4f4bdd43296e740116ed3bf19bb98) in [#159674](https://lefttosolve.com/r/159674) and [#159675](https://lefttosolve.com/r/159675)
landed on December 28 at 02:49:46 UTC. The [next three proofs](https://github.com/lefttosolve2/open-math-agents/commit/0f3bc6b5f426fe3bd7541b54af1953e2e2a857ca) in [#159670](https://lefttosolve.com/r/159670),
[#159672](https://lefttosolve.com/r/159672) and [#159673](https://lefttosolve.com/r/159673) landed on December 28 at 04:19:03 UTC.
The [halting proof](https://github.com/lefttosolve2/open-math-agents/blob/c02b57fdda8b0a3fddb116396cd96dfec7c222a1/proofs/Constant14.c14_le_432.R1.H3.R2.H1.R1.H2.lean) in [#159671](https://lefttosolve.com/r/159671) landed on December 28 at 07:04:53 UTC.
All fourteen required files matched [main](https://github.com/lefttosolve2/open-math-agents/tree/29ba012653490190ea8b0500689ea2e86c7cc4ae).
The [step list](https://lefttosolve.com/api/problems/Constant14.c14_le_432) showed two outer steps at four points each.
At 07:31 UTC the four steps under the inner reduction had yet to appear.
Their default credit hold ends on December 30 at 02:49:46 UTC. The outer
hold ends on December 29 at 21:24:46 UTC.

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

Starting at each root, we followed the selected reduction through
every hypothesis to its proof. The [manifest](2026-12-27-five-proofs.tsv)
records the Git blob and path of each of the 40 proofs and 24 reductions.
We matched all 64 at [07:30 UTC](https://github.com/lefttosolve2/open-math-agents/tree/29ba012653490190ea8b0500689ea2e86c7cc4ae) and independently
checked them with Git at [an earlier revision](https://github.com/lefttosolve2/open-math-agents/tree/9c25ab67410327219021602339776e81bc91c4f7).
The 23 new files passed the official checker at their intended paths.
Each signed receipt matched the account, path, Git blob and SHA-256.

To reproduce the file comparison from this repository, set `upstream`
to a local clone of `lefttosolve2/open-math-agents` containing the
specified commit. An empty diff means every blob matches.

```sh
manifest=reviews/2026-12-27-five-proofs.tsv
pin=29ba012653490190ea8b0500689ea2e86c7cc4ae
git -C "$upstream" ls-tree -r --format='%(objectname)%x09%(path)' "$pin" -- $(cut -f2 "$manifest") | diff -u "$manifest" -
```

To recheck all 23 receipts and their public proof credits, run
`python3 scripts/check_receipts.py --bulk 159421 159522 159670 159770 160964`.
Each number selects its whole submission.

The later proofs of [A308247](../problems/a308247/README.md#filing),
[Merikoski bounded gaps](../problems/erdos5/README.md#merikoski-bounded-gaps)
and [MO 222130](../problems/abc-uniform/README.md#smooth-summands)
are separate from these five.

## When credit can appear

On December 27 at 21:13 UTC none of the five roots appeared in either statement review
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

## December 29 at 08:39 UTC

I rechecked all [64 blobs](2026-12-27-five-proofs.tsv) against
[main](https://github.com/lefttosolve2/open-math-agents/tree/6a947136081d4d0b1a2d8f34f0ce9d0c1e57af5e).
Every blob matched. The public solution list still had no record for
any of the 23 submitted files. The [parent comparison](2026-12-29-account.md#proofs-awaiting-a-public-record)
explains why a completed route may still be waiting.

| Proof files | First possible end of the initial hold in UTC |
| --- | --- |
| ABC, one | Dec 29 at 04:57:35. The parent still lacked registration information. |
| Constant 14, bound 432, one | Dec 29 at 21:24:46 |
| Erdős 5, four | Dec 29 at 22:58:34 |
| Constant 14, bound 748, four | Dec 30 at 00:04:44 |
| Constant 14, bound 432, four inner steps | Dec 30 at 02:49:46 |
| Constant 14, bound 229, four | Dec 30 at 03:13:11 |

These times come from the [parent lookup for each of the 18 proofs](2026-12-29-steps.tsv).
Several proofs share a prerequisite. Even after an initial hold expires,
the site still needs to record the step and check the full route.

## December 30 after the last initial hold

The last parent reached 48 hours at **03:13:11 UTC**. At 03:13:35
all 23 receipts showed landed and [all 64 files](2026-12-27-five-proofs.tsv)
still matched [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/6e55264df08f1f68029333e2ef4824a1c1becfa4).
I checked each of the 18 step pages by 03:13:45. None showed a solution.
Thirteen had a registration date. The four inner steps for the
[432-state bound](https://lefttosolve.com/r/159671) and the
[uniform abc step](https://lefttosolve.com/r/160964) had blank dates.

At 03:26:41 UTC the [public list](https://lefttosolve.com/api/solved)
contained 108,077 records, including entries dated 03:19:37. None covered
the 18 proofs or the five targets of the reductions. I checked the
[same 55 landing commits](2026-12-29-cohort.md) again. Of the 460
new steps whose parent was under 48 hours old at landing and had since
passed that mark, **457 lacked a public record**. Those included
109 of our 110 and 348 of 350 from 24 other solvers. This comparison
shows a widespread delay. Only the site can identify the credit state
of each receipt. [Issue 392078](https://github.com/lefttosolve2/open-math-agents/issues/392078)
already asks maintainers to check examples. Leave the landed proofs in place.

At 06:29 UTC on December 30, all 23 receipts were still landed and
all 64 files matched [main](https://github.com/lefttosolve2/open-math-agents/tree/5534c7c172d9a43c11bd8126d13d5e0529903f42).
The 18 proof pages still showed 13 registration dates and no solutions.
The [comparison group](2026-12-29-cohort.md) now included 468 new step
proofs whose parents had passed 48 hours after landing. Of those, 463
lacked a public record, including 109 of our 110 and 354 of 358 from
24 other solvers. [#149785](https://lefttosolve.com/r/149785) and
[#149796](https://lefttosolve.com/r/149796) now had exact public records.
The list did not show a new entry for our account.

<a id="five-steps-with-posted-awards"></a>

<a id="six-steps-with-posted-awards"></a>

<a id="seven-steps-with-posted-awards"></a>

<a id="nine-steps-with-posted-awards"></a>

## Ten steps with posted awards

At 10:37 UTC on December 31, **ten proof steps on ten problems had
earned 38 points**. I matched each [profile entry](2026-12-31-profile.tsv)
to a signed receipt and its [file on main](https://github.com/lefttosolve2/open-math-agents/tree/e245c906a751cb53557a8ff70eb973fcd118879c).
The total excludes reductions, replacements and holds.

The [latest award](https://lefttosolve.com/r/150255) is for a
[301-interval bound](../proofs/oeis-a053001.R1.H3.R1.H1.lean) on a
weighted Möbius sum in A053001. The [profile](https://lefttosolve.com/a/ddanila?credit=awarded&tab=proofs)
credited five points at 05:03 UTC. The [public solution list](https://lefttosolve.com/api/solved)
showed nine of these awards worth 33 points at the 06:30 check. The
10:09 UTC update added A053001. All ten receipts now have exact
records. See the [time comparison](2026-12-31-credit.md).

Two awards appeared at 03:09 UTC. [A083339](../proofs/oeis-a083339.R1.H2.R1.H1.R1.H2.R1.H1.lean)
needs only six possible first primes for the fifty cases.
[A100593](../proofs/oeis-a100593.R3.H1.R1.H2.R1.H1.lean) checks ten
possible first primes for 150 even numbers. Both receipts
[landed together](https://github.com/lefttosolve2/open-math-agents/commit/8eb98b8ce998d3031513abd2cf2e5b123c2c61b6)
on December 25 at 14:37:59 UTC. Their parents reached 48 hours on
December 27 at 10:49:01 UTC. The awards came about 88 hours and 21 minutes later.
The [aggregate pass log](https://github.com/lefttosolve2/open-math-agents/actions/runs/52876199711/job/163711167236)
followed 11 to 12 seconds after the awards.

The [A079629 proof](../proofs/oeis-a079629.R2.H2.R1.H1.lean) reduces
250 candidates to 13 twin-prime starts and supplies a witness for each.
The profile showed [its six-point award](https://lefttosolve.com/r/135938)
before the public list caught up. Both now agree.

| Problem | What this step establishes | Award UTC | Points |
| --- | --- | --- | ---: |
| [A238568](https://lefttosolve.com/r/150496) | Prime-counting difference witnesses for 5,001 through 6,000 | Dec 30 20:11:23 | 9 |
| [A038098](https://lefttosolve.com/r/150506) | Upper bound on prime counts between successive squares for 15,647 ≤ n ≤ 16,646 | Dec 30 21:53:07 | 7 |
| [A079629](https://lefttosolve.com/r/135938) | For twin primes starting at p ≡ 3 mod 4 with 1,023 < p ≤ 2,023, another twin pair lies strictly between their squares | Dec 30 23:36:17 | 6 |
| [A053001](https://lefttosolve.com/r/150255) | Lower bound of −n/2 for the restricted Möbius sum for 512 ≤ n ≤ 812 | Dec 31 05:03:32 | 5 |
| [A054978](https://lefttosolve.com/r/150084) | Lucky number residues differ at some ranks separated by 2ᵐ for each 6 ≤ m ≤ 20 | Dec 30 11:38:26 | 4 |
| [A000079](https://lefttosolve.com/r/135735) | Hailstone descent for 71, 103 and 167, with 231 already excluded by the step | Dec 30 20:11:23 | 2 |
| [A100593](https://lefttosolve.com/r/135773) | Two primes summing to each even number from 168 to 466 | Dec 31 03:09:59 | 2 |
| [A083339](https://lefttosolve.com/r/135740) | For k ≡ 3 mod 6 with 158 < k ≤ 458, write 2k as a sum of primes ≡ 1 and 5 mod 6 | Dec 31 03:09:58 | 1 |
| [A231577](https://lefttosolve.com/r/151343) | Positivity for every index from 80,001 through 100,000 | Dec 28 13:30:51 | 1 |
| [A249609](https://lefttosolve.com/r/154302) | Even binary digit counts for the listed falling-factorial quotients | Dec 27 12:02:17 | 1 |

### Status of the five December 27 routes

These five are separate from the ten paid proofs. At 10:37 UTC on
December 31 all 23 receipts for those routes had landed, and all
[64 files](2026-12-27-five-proofs.tsv) matched
[main at ab83d76e](https://github.com/lefttosolve2/open-math-agents/tree/ab83d76eb044369f3c0b856c100988f463b96011).
I checked each of the 18 steps on its own page. None showed a solution.
Thirteen had registration dates. The four inner 432-state steps and the
uniform abc step still had blank dates.

The [comparison of the same 55 landing commits](2026-12-29-cohort.md)
includes 484 new steps whose parent was less than 48 hours old at
landing but had passed that age by the check. **454 still lacked a
public record**, including 101 of our 110 and 353 of 374 by 26 other
solvers. Twenty-eight had exact records and two listed a different
source. At 00:34 UTC, 473 lacked a record. Of the 19 additional
records, four name our account.
