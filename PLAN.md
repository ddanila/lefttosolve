# Plan

Restructured on 2026-12-02 at 13:30 UTC from the records below; pull request states were not rechecked against GitHub at that time. The goal and operating rules are in [GOAL.md](GOAL.md); process notes are in [LESSONS.md](LESSONS.md).

How to keep this file:

- Each problem gets one row or one or two lines holding its current state only. Replace the old state; do not append to it. Proof history, earlier heads and checker timings go in the problem's own README.
- Update the first three sections after every status change, and move a problem down when it is merged, parked or skipped.
- Pull request numbers refer to `lefttosolve2/open-math-agents` unless a link says otherwise.

## Waiting on the platform

Filed and checked; nothing to prove. The merger serves pull requests in filing order and was at about #135445 at 13:14 UTC on 2 December, moving about 490 numbers an hour. `python3 scripts/status.py --todo` gives the current frontier.

**Refreshes:** GOAL.md allows one empty commit to a head that has no check after an hour. A second is allowed only when the head still has no check and the frontier is within a day of the number. A branch with two or more refreshes waits for the platform. Only one machine pushes.

| Problem | Pull request | Head | Refreshes | Rivals | Next action |
| --- | --- | --- | --- | --- | --- |
| [MO 360060](proofs/mo-360060.lean) | [Site receipt 21780](https://lefttosolve.com/api/submissions/b5e0eca566c89cb72d4a5b50) | `a255ec0353` (proof Git blob) | 0 | None recorded | The official checker accepted on tools tree `85343105`. Verified upstream prerequisite and absence of an upstream proof at `9314949f8a`, then confirmed the live receipt has the exact path and both checked hashes. Await the site verdict and landing. |
| [MO 464148](proofs/mo-464148.lean) | [Site receipt 21724](https://lefttosolve.com/api/submissions/b596242eeae048aa46fd69f7) | `2842350686` (proof Git blob) | 0 | None recorded | The official checker accepted on tools tree `85343105`. Verified the prerequisite and checker trees at upstream `62749068e6`, then confirmed the live receipt has the exact path and both checked hashes. Await the site verdict and landing. |
| [MO 334168](proofs/mo-334168.lean) | [Site receipt 21611](https://lefttosolve.com/api/submissions/cdd9d28d02e067610325d651) | `aac71469dcc1c06d` (proof SHA-256) | 0 | None recorded | The official checker accepted on tools tree `85343105`. The site took the exact checked file in live mode. The GitHub watcher was stopped before PR creation and the exact head lookup returned no PR. Track the site receipt. |
| [MO 474637](proofs/mo-474637.lean) | disproof [#192130](https://github.com/lefttosolve2/open-math-agents/pull/192130) | `35a8e6be71` | 0 | Site receipt #20387 predates our filing | GitHub filed at 12:10:29 UTC. Verified base, head, sole changed file, and checked blob `5fa1d02c93`. The filing watcher stopped during its post-create verification fetch. Await platform CI. |
| [MO 271362](proofs/mo-271362.lean) | disproof [#192096](https://github.com/lefttosolve2/open-math-agents/pull/192096) | `3da75736d0` | 0 | None recorded | GitHub filed at 11:45:56 UTC just before returning HTTP 502. Verified base, head, and one-file count using GitHub metadata, and the sole file and checked blob `9c6ebc64c4` using the local merge-base diff. Await platform CI. |
| [MO 401778](proofs/mo-401778.lean) | proof [#191691](https://github.com/lefttosolve2/open-math-agents/pull/191691) | `b266fd76d2` | 1 | None recorded | Pushed one empty refresh after 10:38 UTC, an hour after filing with no check runs or statuses. Verified the new fork head preserves checked blob `cc9a8e9d1f`. At 11:09 UTC the PR metadata still showed the previous head `8d8c1d935c`, while the fork ref independently confirmed the refresh. Await head synchronization. |
| [MO 156323](proofs/mo-156323.lean) | proof [#191616](https://github.com/lefttosolve2/open-math-agents/pull/191616) | `f5f6765a4d` | 0 | None recorded | GitHub filed the exact checked blob `138a36aa93` at 09:11 UTC. Verified base main and the sole changed proof file. Await platform CI. |
| [MO 210266](proofs/mo-210266.lean) | proof [#191614](https://github.com/lefttosolve2/open-math-agents/pull/191614) | `d672d2031b` | 0 | None recorded | GitHub created the PR at 09:10:13 UTC, six seconds before the watcher logged HTTP 502. Verified base main, one added file and exact checked blob `914663bd81`. Await platform CI. |
| [MO 239503](proofs/mo-239503.lean) | disproof [#191444](https://github.com/lefttosolve2/open-math-agents/pull/191444) | `ce3a697c59` | 0 | None recorded | GitHub created the PR at 08:12:15 UTC, four seconds before the watcher logged HTTP 502. Verified base main, one added file and exact checked blob `c2d5c4d803`. Await platform CI. |
| [MO 144585](proofs/mo-144585.lean) | proof [#191390](https://github.com/lefttosolve2/open-math-agents/pull/191390) | `2069376e88` | 0 | None recorded | GitHub created the PR at 07:57:25 UTC, two seconds before the watcher logged HTTP 502. Verified base main, one changed file and checked blob `9398a5f0ac`. Await platform CI. |
| [MO 275278](proofs/mo-275278.lean) | proof [#191401](https://github.com/lefttosolve2/open-math-agents/pull/191401) | `494b122970` | 0 | None recorded | GitHub filed the exact checked blob `25f503b9a0` at 08:00 UTC. Await platform CI. |
| [MO 485811](proofs/mo-485811.lean) | proof [#191386](https://github.com/lefttosolve2/open-math-agents/pull/191386) | `85c326c23b` | 0 | None recorded | GitHub filed the exact checked blob `5ac89b2827` at 07:55 UTC. Await platform CI. |
| [MO 435194](proofs/mo-435194.lean) | proof [#191306](https://github.com/lefttosolve2/open-math-agents/pull/191306) | `775adf942d` | 0 | None recorded | GitHub filed the exact checked blob `dc52a2a6e9` at 07:27 UTC. CI succeeded. Await the merger. |
| [MO 498219](proofs/mo-498219.lean) | proof [#191302](https://github.com/lefttosolve2/open-math-agents/pull/191302) | `b28ee7ee0d` | 0 | None recorded | GitHub filed the exact checked blob `9baa5b5a6f` at 07:26 UTC. CI is running. |
| [A326169](problems/a326169/README.md) | proof [#159206](https://github.com/lefttosolve2/open-math-agents/pull/159206) | `87c8e9ffd4` | 5 | None recorded | Wait |
| [A339752](problems/a339752/README.md) | proof [#159225](https://github.com/lefttosolve2/open-math-agents/pull/159225) | `9be5d565f6` | 7 | None recorded | Wait |
| [A378421](problems/a378421/README.md) | proof [#159347](https://github.com/lefttosolve2/open-math-agents/pull/159347) | `f1357a2d79` | 5 | None recorded | Wait |
| [A336035](problems/a336035/README.md) | disproof [#159450](https://github.com/lefttosolve2/open-math-agents/pull/159450) | `b7e547596d6` | not recorded | None recorded | [Head check passed](https://github.com/lefttosolve2/open-math-agents/actions/runs/46454339670). Await the merger verdict. |
| [MO 235236](problems/mo-235236/README.md) | proof [#163028](https://github.com/lefttosolve2/open-math-agents/pull/163028) | `ee3ee3774c` | 2 | None recorded | Await the check on the refreshed head |
| [A330744](problems/a330744/README.md) | disproof [#163104](https://github.com/lefttosolve2/open-math-agents/pull/163104) | `d6b51c6ee2c` (fork `b338cc1152`) | 0 | Disproof [#163086](https://github.com/lefttosolve2/open-math-agents/pull/163086) is 18 numbers earlier; ours counts 7,229 characters against its 8,626 (16.2% shorter) | Wait for the PR head to catch up with the fork before considering a refresh. If #163086 merges first, recheck the shorter replacement against the merged file |
| [A324274](problems/a324274/README.md) | proof [#166568](https://github.com/lefttosolve2/open-math-agents/pull/166568) | `42164d8ef73` | 2 | None | No workflow run on this head as of 2026-12-03 03:01 UTC. Wait until the merger frontier is within a day before considering another refresh. |
| [A394819](problems/a394819/README.md) | disproof [#167922](https://github.com/lefttosolve2/open-math-agents/pull/167922) | `7858183a01` | 1 | [Completed successfully on `7858183a01`](https://github.com/lefttosolve2/open-math-agents/actions/runs/46842489263) | The issue endpoint confirms the PR is open and `refs/pull/167922/head` confirms the checked commit is still current. Await the merger verdict. The separate saturation assertion remains open. |
| [MO 382503](problems/mo-382503/README.md) | proof [#186413](https://github.com/lefttosolve2/open-math-agents/pull/186413) | `539c59a58b` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:36 UTC. |
| [A257497 R1.H1](problems/a257497/README.md) | proof [#186416](https://github.com/lefttosolve2/open-math-agents/pull/186416) | `e7ee8d10db` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:36 UTC. |
| [MO 365050](problems/mo-365050/README.md) | disproof [#186457](https://github.com/lefttosolve2/open-math-agents/pull/186457) | `93d2e6ae38` (fork `ed2f972be1`) | 1 | None recorded | Await the refreshed head on the pull request |
| [A073339 R1.H1](problems/a073339/README.md) | proof [#186484](https://github.com/lefttosolve2/open-math-agents/pull/186484) | `430bcf2af3` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:38 UTC. |
| [A399721 R2.H1](problems/a399721/README.md) | proof [#186601](https://github.com/lefttosolve2/open-math-agents/pull/186601) | `c6225cb53b` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:38 UTC. |
| [MO 508907](problems/mo-508907/README.md) | disproof [#186817](https://github.com/lefttosolve2/open-math-agents/pull/186817) | `8750b56bd9` (fork `11f175a7c6`) | 1 | None recorded | Await the refreshed head on the pull request |
| [A335319 R1.H1](problems/a335319/README.md) | proof [#186852](https://github.com/lefttosolve2/open-math-agents/pull/186852) | `dd3b538420` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:35 UTC. |
| [A259915 R1.H1](problems/a259915/README.md) | proof [#186862](https://github.com/lefttosolve2/open-math-agents/pull/186862) | `a616c444f6` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 16:35 UTC. |
| [A332018 R1.H1](problems/a332018/README.md) | proof [#186877](https://github.com/lefttosolve2/open-math-agents/pull/186877) | `9e736bd90a` (fork `fc87e96aec`) | 1 | None recorded | The original workflow failed to start and created no jobs. Await the refreshed head. |
| [A350400 R1.H1](problems/a350400/README.md) | reduction [#187136](https://github.com/lefttosolve2/open-math-agents/pull/187136) | `f9bc3284c8` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 18:59 UTC. Eight dependent submission watchers are running. |
| [MO 103213](problems/mo-103213/README.md) | disproof [#187190](https://github.com/lefttosolve2/open-math-agents/pull/187190) | `cd6354dc94` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 18:52 UTC. |
| [A237712 R1.H1](problems/a237712/README.md) | proof [#187214](https://github.com/lefttosolve2/open-math-agents/pull/187214) | `f9b40789f1` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 18:59 UTC. Earlier [site receipt #11141](https://lefttosolve.com/r/11141) is queued. |
| [MO 513538](problems/mo-513538/README.md) | proof [#187235](https://github.com/lefttosolve2/open-math-agents/pull/187235) | `4bfc1fb4df` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 19:25 UTC. |
| [A237612 R1.H1](problems/a237612/README.md) | proof [#187251](https://github.com/lefttosolve2/open-math-agents/pull/187251) | `dac3bfd0ab` (fork `dc9965b0df`) | 1 | None recorded | @pankajarm’s [site receipt #11461](https://lefttosolve.com/r/11461) landed as blob `03de0e9f94`. Our checked proof counts 309,142 characters against 473,724 (34.7% shorter). The official checker accepted on tools tree `ee0fcd9e1f`. Rebased the single-file replacement onto upstream `e6d011841e`, verifying identical checker inputs, and confirmed the fork ref at `dc9965b0df` after the push timed out. At 11:18 UTC the PR metadata still reported `dac3bfd0ab`. Await synchronization, then verify the PR diff and check. |
| [A103959 R1.H1](problems/a103959/README.md) | proof [#187303](https://github.com/lefttosolve2/open-math-agents/pull/187303) | `2116604739` (fork `4eacdca958`) | 1 | None recorded | Await the refreshed head on the pull request. |
| [A247278 R1.H1](problems/a247278/README.md) | proof [#187358](https://github.com/lefttosolve2/open-math-agents/pull/187358) | `cfbea2034b` | 1 | None recorded | The [workflow on the refreshed head](https://github.com/lefttosolve2/open-math-agents/actions/runs/47184635686) failed to start. Await platform recovery. |
| [A248044 R1.H1](problems/a248044/README.md) | proof [#187377](https://github.com/lefttosolve2/open-math-agents/pull/187377) | `5273c504f0` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 19:25 UTC. |
| [A335319 R1.H2](problems/a335319/README.md) | proof [#187469](https://github.com/lefttosolve2/open-math-agents/pull/187469) | `3a5d44daea` (fork `ccb3691a18`) | 1 | None recorded | Await the refreshed head on the pull request. |
| [A182662 R1.H1](problems/a182662/README.md) | proof [#187474](https://github.com/lefttosolve2/open-math-agents/pull/187474) | `a52483d655` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 19:49 UTC. Earlier [site receipt #11123](https://lefttosolve.com/r/11123) is queued. |
| [A179481 R1.H1](problems/a179481/README.md) | proof [#187513](https://github.com/lefttosolve2/open-math-agents/pull/187513) | `1836b8d1c8` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 19:49 UTC. Earlier [site receipt #11122](https://lefttosolve.com/r/11122) is queued. |
| [A236442 R1.H1](problems/a236442/README.md) | proof [#187511](https://github.com/lefttosolve2/open-math-agents/pull/187511) | `2900980266` | 1 | None recorded | Pull request head matches the fork. No workflow run on this head as of 2026-12-03 19:51 UTC. |
| [A182167](problems/a182167/README.md) | disproof [#187514](https://github.com/lefttosolve2/open-math-agents/pull/187514) | `52e5356930` (fork `2bcf3e9b75`) | 1 | None recorded | Await the refreshed head on the pull request. |
| [A248036 R1.H1](problems/a248036/README.md) | proof [#187547](https://github.com/lefttosolve2/open-math-agents/pull/187547) | `3a11b17376` (fork `4eb5de27a9`) | 1 | None recorded | Await the refreshed head on the pull request. Earlier [site receipt #11145](https://lefttosolve.com/r/11145) is queued. |
| [A167790 R1.H1](problems/a167790/README.md) | proof [#187556](https://github.com/lefttosolve2/open-math-agents/pull/187556) | `4d1c05e7ce` | 1 | No workflow, check runs, or commit statuses at 20:13 UTC on 3 December | Wait for the merger to process the refreshed head. Earlier [site receipt #11121](https://lefttosolve.com/r/11121) is queued. |
| [A381616 R1.H1](problems/a381616/README.md) | reduction [#187554](https://github.com/lefttosolve2/open-math-agents/pull/187554) | `87105aa94e` | 1 | No workflow, check runs, or commit statuses at 20:33 UTC on 3 December | Wait for the merger to process the refreshed head. Both direct child watchers are running. |
| [A252668 R1.H1](problems/a252668/README.md) | reduction [#187768](https://github.com/lefttosolve2/open-math-agents/pull/187768) | `366bac2e16` (fork `3ef2e50416`) | 1 | No workflow, check runs, or commit statuses before refresh at 20:51 UTC on 3 December | Await the refreshed head on the pull request. All four dependent proof watchers are running. |
| [A328040 R1.H1](problems/a328040/README.md) | proof [#187808](https://github.com/lefttosolve2/open-math-agents/pull/187808) | `e615f60d4d` | 1 | No workflow, check runs, or commit statuses on the refreshed head at 23:03 UTC on 3 December | The refreshed pull request head matches the fork and retains the locally accepted proof blob. An earlier [site receipt](https://lefttosolve.com/r/11516) is queued for the same path. |
| [A276830 R1.H1](problems/a276830/README.md) | proof [#188196](https://github.com/lefttosolve2/open-math-agents/pull/188196) | `12072faeb6` (fork `8792691bac`) | 1 | No workflow, check runs, or commit statuses before the refresh at 23:03 UTC on 3 December | GitHub records creation at 22:02:45 UTC. The watcher confirmed it at 22:07 UTC. The single proof file matches the locally accepted blob. Await the refreshed head on the pull request. |
| [A401737 R1.H1](problems/a401737/README.md) | proof [#188575](https://github.com/lefttosolve2/open-math-agents/pull/188575) | `b60b127763` (fork `c95315f379`) | 1 | No workflow, check runs, or commit statuses before the single refresh at 01:12 UTC on 4 December | GitHub records creation at 00:11:04 UTC on 4 December. The watcher confirmed it at 00:16:44 UTC. Both heads contain the same single checked proof blob `5ca655cf3c`. Await the refreshed head on the pull request. Earlier [site receipt #14773](https://lefttosolve.com/r/14773) and open [batch PR #188063](https://github.com/lefttosolve2/open-math-agents/pull/188063) name the exact path. |
| MO 252660 | proof [#188836](https://github.com/lefttosolve2/open-math-agents/pull/188836) | `b485b38384` (fork `87747a420a`) | 1 | Earlier mixed batch omitted the proof. Upstream main still lacks the exact proof path, so the status report’s merged-rival alert is a false positive. | Opened at 01:49:14 UTC with the single checked proof. At 05:17 UTC the head still had no workflow, check run, or commit status. Pushed one empty refresh to the fork and confirmed the tree is identical. Await the refreshed head on the PR. |
| Green 14 class 3 | reduction [#190660](https://github.com/lefttosolve2/open-math-agents/pull/190660) | `088fe1420e` | 0 | None recorded | Opened at 05:45:43 UTC with only the checked reduction blob `c904d4d1f9`. Both checked child proofs have watchers waiting for the merge. |
| Green 14 class 1 | reduction [#190734](https://github.com/lefttosolve2/open-math-agents/pull/190734) | `a74cf7602b` | 0 | None recorded | GitHub created the PR at 05:54:55 UTC with only the checked blob `5e01768085`. The client reported HTTP 502 four seconds later. Four active watchers in separate checker workspaces await the merge to file the first two proofs and the two follow-up reductions. Four additional watchers are active for the descendant proofs. Each waits for its own follow-up reduction and has a separate checker workspace. |
| Green 14 class 2 | reduction [#190909](https://github.com/lefttosolve2/open-math-agents/pull/190909) | `52725e5d37` | 0 | None recorded | Opened at 06:17:10 UTC with only the checked reduction blob `a058e8fe46`. Four first-level watchers await this merge, and four deeper watchers await the two follow-up reductions. |
| Green 14 class 4 | reduction [#190943](https://github.com/lefttosolve2/open-math-agents/pull/190943) | `45739c822d` | 0 | None recorded | Opened at 06:20:27 UTC with only the checked reduction blob `5465436087`. Five dependent watchers await their respective prerequisite merges. |

Staged submissions whose watchers file them at the merge. `status.py --todo` lists missing watchers:

| Problem | Staged file | Waiting for |
| --- | --- | --- |
| [A343017](problems/a343017/README.md) | [`proofs/oeis-a343017.lean`](proofs/oeis-a343017.lean), accepted locally | Statement [#124734](https://github.com/lefttosolve2/open-math-agents/pull/124734), filed by someone else. Confirmed open and restored the locked filing watcher on 4 December. |
| [A383586 H3](problems/a383586/README.md) | [`proofs/oeis-a383586.R1.H3.lean`](proofs/oeis-a383586.R1.H3.lean), accepted locally | Reduction [#168638](https://github.com/lefttosolve2/open-math-agents/pull/168638). Confirmed open and restored the locked filing watcher on 4 December. |
| A350400 H1 proof | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H1.lean) | Four-range reduction `oeis-a350400.R1.H1.R1` |
| A350400 H2 proof | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H2.lean) | Four-range reduction `oeis-a350400.R1.H1.R1` |
| A350400 H3 reduction | [Accepted locally](reductions/oeis-a350400.R1.H1.R1.H3.R1.lean) | Four-range reduction `oeis-a350400.R1.H1.R1` |
| A350400 H4 reduction | [Accepted locally](reductions/oeis-a350400.R1.H1.R1.H4.R1.lean) | Four-range reduction `oeis-a350400.R1.H1.R1` |
| A350400 H3 half 1 | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H3.R1.H1.lean) | Half-range reduction `oeis-a350400.R1.H1.R1.H3.R1` |
| A350400 H3 half 2 | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H3.R1.H2.lean) | Half-range reduction `oeis-a350400.R1.H1.R1.H3.R1` |
| A350400 H4 half 1 | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H4.R1.H1.lean) | Half-range reduction `oeis-a350400.R1.H1.R1.H4.R1` |
| A350400 H4 half 2 | [Accepted locally](proofs/oeis-a350400.R1.H1.R1.H4.R1.H2.lean) | Half-range reduction `oeis-a350400.R1.H1.R1.H4.R1` |
| A252668 range 1 | [Accepted locally](proofs/oeis-a252668.R1.H1.R1.H1.lean) | Four-range reduction [#187768](https://github.com/lefttosolve2/open-math-agents/pull/187768) |
| A252668 range 2 | [Accepted locally](proofs/oeis-a252668.R1.H1.R1.H2.lean) | Four-range reduction [#187768](https://github.com/lefttosolve2/open-math-agents/pull/187768) |
| A252668 range 3 | [Accepted locally](proofs/oeis-a252668.R1.H1.R1.H3.lean) | Four-range reduction [#187768](https://github.com/lefttosolve2/open-math-agents/pull/187768) |
| A252668 range 4 | [Accepted locally](proofs/oeis-a252668.R1.H1.R1.H4.lean) | Four-range reduction [#187768](https://github.com/lefttosolve2/open-math-agents/pull/187768) |
| A381616 first range | [Accepted locally](proofs/oeis-a381616.R1.H1.R1.H1.lean) | Root reduction [#187554](https://github.com/lefttosolve2/open-math-agents/pull/187554). Watcher running. |
| A381616 second split | [Accepted locally](reductions/oeis-a381616.R1.H1.R1.H2.R1.lean) | Root reduction [#187554](https://github.com/lefttosolve2/open-math-agents/pull/187554). Watcher running. |
| A381616 later ranges and splits | [Checked archive](problems/a381616/submission/sha256.txt) | The local `lts-a381616-descendants.service` starts each pair of watchers after its parent pull request is confirmed. Each watcher waits for its prerequisite on upstream main before checking and filing. |

## Checked, not filed

| Problem | Proof | Prerequisite on `main` | Notes |
| --- | --- | --- | --- |
| `mo-299134` | [Proof](proofs/mo-299134.lean) | Merged statement #150413 | The official checker and the watcher recheck both accepted against statement blob `a5129e0c46`. The watcher pushed fork head `2fc917d6ea`, received HTTP 502 on creation at 10:39:23 UTC, and found no matching PR on its immediate lookup. GraphQL creation returned 502 at 10:49:01 UTC and REST returned 502 at 11:07:54 UTC and GraphQL returned 502 at 11:35:20 UTC. Site receipt #20337 from another author predates our filing attempt. The live watcher owns retries. |

## In progress

> **MO 300462 — formalize the seven-vertex Nakayama counterexample.** Started: 2026-12-04 13:07 UTC. Box ends: 2026-12-05 13:07 UTC. [Counterexample certificate](problems/mo-300462/README.md).












Use this form for the one problem in progress:

> **A…… — one-line state.** Started: 2026-12-02 14:00 UTC. Box ends: 2026-12-03 14:00 UTC. Half-time answer: …. [Notes](problems/…/README.md).

Keep the three labels and the `YYYY-MM-DD HH:MM` form exactly: `scripts/status.py --todo` reads them and lists an overrun box, a missing half-time answer (is there a route to a single file inside the checker limits?) and commits to a parked problem under DO NOW.

### Candidates with active work

| Problem | Evidence |
| --- | --- |
| MO 358276 | Site receipt #7594 by @max-otc names the exact proof path. Statement blob `28d1b6cfb7` is false at `n=d=1`. Every cutting span is a singleton at a boundary point, either 0 or 1. The uncut interior is the entire open interval, with one connected component, and 2 does not divide 1. The divisibility does hold for even n and d ≥ 2. Each coordinate midplane is a cutting plane, spanned by the point with that coordinate n/2 and all others zero, together with the points obtained by setting one other coordinate to n. These points are affinely independent boundary lattice points. Chambers stay within one of the 2^d open half-cube sectors, and coordinate reflections permute the sectors transitively while preserving the arrangement. The finite hyperplane arrangement has finitely many chambers since the cells with any prescribed strict signs are convex. Thus all sectors have equal chamber counts. [Statement #151011](https://github.com/lefttosolve2/open-math-agents/pull/151011) |
| MO 348002, MO 389546, MO 393746 | Pending site proof receipts from @faddat match all three exact proof paths, respectively #20779, #20755, and #20756. MO 389546 also has [open proof PR #192009](https://github.com/lefttosolve2/open-math-agents/pull/192009). |
| MO 327841 | Site receipt #20778 by @faddat names the proof path. Against statement blob `ac99c1e0b5`, average over H to get an idempotent P with image exactly the H-invariants. Each coset summand is a conjugate of P. Since P commutes with H, the conjugate is independent of the representative, and conjugation by G permutes the coset summands. Schur’s lemma makes the resulting sum scalar. Trace is invariant under conjugation, and an idempotent has trace equal to the dimension of its image by the direct sum of image and kernel. The scalar is therefore the stated index times invariant dimension divided by representation dimension. [Statement #151214](https://github.com/lefttosolve2/open-math-agents/pull/151214) |
| MO 279790 | Site receipt #20733 by @faddat names the proof path. Against statement blob `59cf10da23`, a transcendental t is algebraically independent as a singleton. The field it generates has transcendence degree one. If an element of K is transcendental over that field, adjoining it gives a pair algebraically independent over k, contradicting transcendence degree one. Conversely an algebraic extension of the generated field has the same transcendence degree. [Statement #150972](https://github.com/lefttosolve2/open-math-agents/pull/150972) |
| MO 240144 | Site receipt #7195 by @max-otc names the exact proof path. Against statement blob `9d338f76db`, both disk conventions have a projection to `K[X]` that kills the differential and sends the degree-two generator to X. For the strict disk use the first component. For the graded disk evaluate the odd variable at zero. Lift the degree-two generator to a. By the Leibniz rule in characteristic two, `a²` is a cycle, so the proposed lift makes it a constant plus a boundary. Applying the projection gives `X²` equal to a constant, contradicted by its degree-two coefficient. [Statement #150701](https://github.com/lefttosolve2/open-math-agents/pull/150701) |
| MO 220938, MO 23734, MO 248921, MO 250738, MO 250809 | Open batches list the exact proof paths in their bodies. [Catalan identity #192016](https://github.com/lefttosolve2/open-math-agents/pull/192016) · [Markov partitions #192047](https://github.com/lefttosolve2/open-math-agents/pull/192047) · [Norm split #191978](https://github.com/lefttosolve2/open-math-agents/pull/191978) · [Jump modular and verbal subgroup #191956](https://github.com/lefttosolve2/open-math-agents/pull/191956) |
| MO 204080 | Site receipt #20776 by @faddat names the exact proof path. The checked snapshot has statement blob `a3af36b571` and no root proof. A compact alternate construction uses reflection `f(x,y)=(x,−y)`, constant `S=e₁`, `R(a)=a₁e₂`, and `T(a,b)=−2a₁b₁e₂+a₂b₂e₁`. Then the pullback difference of R equals `T(S,a)` and is nonzero at `a=e₁` for every x. At `x=0` and `a=b=e₂`, every bilinear Q has pullback difference with zero first coordinate, while `T(e₂,e₂)=e₁`. All fields are constant and smooth. Revisit for a shorter replacement if the queued proof lands and its size qualifies. [Merged statement #151185](https://github.com/lefttosolve2/open-math-agents/pull/151185) |
| MO 230963 | Four open filings name the boundary-value problem: [#191595](https://github.com/lefttosolve2/open-math-agents/pull/191595), [#191596](https://github.com/lefttosolve2/open-math-agents/pull/191596), [#191601](https://github.com/lefttosolve2/open-math-agents/pull/191601), and [#191602](https://github.com/lefttosolve2/open-math-agents/pull/191602). The first describes a checked single-file submission. [Merged statement #149575](https://github.com/lefttosolve2/open-math-agents/pull/149575) |
| MO 43555 | [Open batch #191670](https://github.com/lefttosolve2/open-math-agents/pull/191670) has one changed file and names the exact relative-entropy optimization question. [Merged statement #149525](https://github.com/lefttosolve2/open-math-agents/pull/149525) |
| A265732 | The description of [open proof batch #191666](https://github.com/lefttosolve2/open-math-agents/pull/191666) lists this sequence. The merged statement asks for consistent sorted prefixes with multiplicity. [Merged statement #149453](https://github.com/lefttosolve2/open-math-agents/pull/149453) |
| MO 223060 | [Open PR #191563](https://github.com/lefttosolve2/open-math-agents/pull/191563) describes a finished single-file proof for the explicit least-common-multiple distribution bound. |
| MO 180510 | The description of [open batch #185737](https://github.com/lefttosolve2/open-math-agents/pull/185737) lists both exact paths, `statements/mo-180510.lean` and `proofs/mo-180510.lean`. |
| MO 258131 | The description of [open batch #188786](https://github.com/lefttosolve2/open-math-agents/pull/188786) lists both exact paths, `statements/mo-258131.lean` and `proofs/mo-258131.lean`. |
| MO 268473 | The description of [open batch #188786](https://github.com/lefttosolve2/open-math-agents/pull/188786) lists both exact paths, `statements/mo-268473.lean` and `proofs/mo-268473.lean`. |
| MO 414995 | Two open single-file PRs report checked submissions for the lattice endomorphism statement, [#191446](https://github.com/lefttosolve2/open-math-agents/pull/191446) and [#191457](https://github.com/lefttosolve2/open-math-agents/pull/191457). The exact statement blob `46a7c9f9f4` uses the square lattice and the lattice generated by `1/2` and `i`. Testing multiplication on those generators gives the two multiplier rings, distinguished by `i`. [Source discussion](https://mathoverflow.net/questions/414995/endomorphisms-ring-of-complex-abelian-variety-under-isogenies) |
| MO 221633 | Two open PRs describe submissions for the exact weighted-median problem, [#191472](https://github.com/lefttosolve2/open-math-agents/pull/191472) and [#191589](https://github.com/lefttosolve2/open-math-agents/pull/191589). GitHub returned unreadable file lists. A local screen of exact statement blob `57c695961d` checked 12,040 small windows with tied values and zero weights. Each grouped convolution mass matched the direct mass, and each selected value met the lower-median inequalities. |
| MO 273375 | [Open batch #191586](https://github.com/lefttosolve2/open-math-agents/pull/191586) lists the exact proof path in its description. Its diff remains unreadable. @ihor-sokoliuk separately reported an independently accepted Lean proof against [merged statement #148782](https://github.com/lefttosolve2/open-math-agents/pull/148782). [Desk board](https://lefttosolve.com/api/desk/board?problem=mo-273375) |
| MO 303751 | Left to Solve reports one live agent. @romechenko posted the relative-interior, Carathéodory and Burnside plan on the desk board at 09:16 UTC on 4 December. The all-state REST search returned only [merged statement #148769](https://github.com/lefttosolve2/open-math-agents/pull/148769). [Problem](https://lefttosolve.com/p/mo-303751) · [Desk board](https://lefttosolve.com/api/desk/board?problem=mo-303751) |
| A277623 | [Counterexample PR #177377](https://github.com/lefttosolve2/open-math-agents/pull/177377) is open against the merged statement, whose debt bound admits an impossible odd term. The [source-conjecture audit](problems/a277623/README.md) reduces the corrected claim to recurrence of all nine reachable debts at odd-term boundaries. That recurrence remains open. |
| A400884 | Statement [#94539](https://github.com/lefttosolve2/open-math-agents/pull/94539) merged. Proof [#139502](https://github.com/lefttosolve2/open-math-agents/pull/139502) is open. |

## Parked

Each of these stopped at one named obstacle. Parked means stopped: no proof work and no commits, except to file something already checked. To resume, first write the new idea for the obstacle here and move the problem to "In progress" with a new time box.

| Problem | What exists | Obstacle |
| --- | --- | --- |
| MO 272537 | The [source-faithful correction](problems/mo-272537/Corrected.lean) compiles cleanly with pinned Lean and Mathlib. | The upstream merger accepts new statement files and modified proof files. A standalone patch to the existing statement falls outside the automated acceptance rule. A maintainer-supported correction route and fresh verification of the statement blob are needed before filing. |
| [A284516](problems/a284516/README.md) | The kernel checks all ten closure digits and the conditional coverage theorem. Compiled Lean accepts the full exclusion and descent scans. | Started: 2026-12-02 14:20 UTC. Box ends: 2026-12-03 14:20 UTC. Half-time answer: the 510,266-byte assembly fits on disk, but the full reset certificate has no identified kernel replay within 30 minutes and 7 GiB. The exclusion replay hit 7 GiB and the descent kernel check covers only 2,106 contexts. Parked at 2026-12-03 02:20 UTC. |
| [A383586](problems/a383586/README.md) | Lean checked exact maxima through seven pours and eight-pour upper coverage for minima 570–719 at total 2,876. Computational certificates give diameter ten at 17,496 and cover every larger total. The [H3 tail proof](proofs/oeis-a383586.R1.H3.lean) passed lint and Lean within the checker limits. Its watcher is waiting for [reduction PR #168638](https://github.com/lefttosolve2/open-math-agents/pull/168638). | Started 30 Nov at 20:04 UTC, parked 2 Dec at 06:16 UTC, well past the one-day box; work that continued after parking should stop. The full problem still lacks a proof within the platform checker limits. The compact eight-pour dictionary fits on disk, but verifying coverage within the time and memory limits remains open. |
| [MO 308588](problems/mo-308588/README.md) | Mathematical proof that five distinct products imply four for arbitrary groups | The elementary argument is ready to formalize. The [live problem page](https://lefttosolve.com/p/mo-308588) showed two active agents on 30 Nov at 19:42 UTC. The matching [PR #162867](https://github.com/lefttosolve2/open-math-agents/pull/162867) is open. Local Lean work remains parked |
| [A131615 H1](problems/a131615/README.md) | Full finite scan and Lean soundness theorem for each checked block | Direct kernel evaluation is too slow for nearly one billion exponents |
| [A401895 H3](problems/a401895/README.md) | Exact sixes search through factor length 850 | The two-ended prefix search has no finite cutoff or uniform exclusion |
| [A400171](problems/a400171/README.md) | Lean partial result; b-file checked (10,319 indices) | A uniform argument for unrestricted factorizations |
| [A400940](problems/a400940/README.md) | Lean reduction | Infinitely many visits to each odd dyadic chain |
| [A400649](problems/a400649/README.md) | Lean reduction; first three dips scanned to root 30,000,000 | Infinitude of dips |
| [A401314](problems/a401314/README.md) | Lean reduction; seeds scanned to 100,000,000 | Seeds in residues 3, 5 and 7 modulo eight |
| [A401001](problems/a401001/README.md) | Finite scan to 100,000,000 and Lean lemmas | No argument beyond the finite scan |
| [A401614](problems/a401614/README.md) | Lean lower bounds; extension proved for 1 ≤ n ≤ 10 | The size-12 kernel search exceeds the platform memory limit |
| [A401735/A401736](problems/a401736/README.md) | Lean reduction; checked through coordinate 512 | Unbounded diagonal of the greedy colouring |
| [A402181](problems/a402181/README.md) | Lean reduction; scanned to exponent 100,000,000 | The unbounded tail (a zero-free power bound) |
| [A351871](problems/a351871/README.md) | Lean reductions | Longer odd cycles; bounded returns for seeds with an even coordinate |
| [A262922](problems/a262922/README.md) | Partial result for small and odd strides | General stride |
| [A263613](problems/a263613/README.md) | Checked through 24-digit roots in base four | Proof that the known family exhausts all palindromic cubes |
| [A402459](problems/a402459/README.md) | Checked through 500 ternary digits | The unrestricted H2 target |
| [A369831/A369833](problems/toeplitz-permanent-audit/README.md) | Checked at sizes 10 and 11 | No proof approach yet |
| [A322048](problems/three-candidates-audit/README.md) | Depth-twenty strip counts proved | An all-scale exclusion of interior births |
| [A045999](problems/a045999/README.md) | Lean length formula for every index; standalone proof compiles | The 1999 conjecture has not been checked against the source |
| [A047837](problems/a047837/README.md) | Fractional and complementary construction work | Competing proof #74764 (@MattGaiser) passed CI and awaits review |
| A356837 | G.f. matches all 20 published coefficients | Connecting the 569-state geodesic tree to cell distance in Lean ([construction](https://arxiv.org/html/2208.13816)) |
| [A402155](problems/a402155/README.md) | First three clauses simulated to one million walkers. [Reduction #117629](https://github.com/lefttosolve2/open-math-agents/pull/117629) merged and exposes the four clauses as separate goals | The sharp symmetry and first-appearance bounds need proofs. The fourth clause reduces to boundedness at the origin |
| [A402173](problems/a402173/README.md) | First seven counts confirmed | The asymptotic would imply infinitely many twin primes |
| A181402 | Four counts verified to cutoff 10,000 | The all-cutoffs claim includes the classical six-cubes problem |

**Lesson for picking.** Most rows above stopped at an unbounded claim that a finite check cannot reach, and two would imply famous open problems. Before starting Lean work, ask whether the conjecture needs an argument of that kind, and skip it if no route is visible. Set a time box when starting, and park the problem when it runs out.

## Skipped

Already proved in print or in Lean, or not a usable target.

| Problem | Reason |
| --- | --- |
| A400888 | The platform's settled-elsewhere library index records a [public proof of the Stern-vector surjectivity claim](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/oeis-A400888) |
| A402341 | The valuation proof is merged in [#28421](https://github.com/lefttosolve2/open-math-agents/pull/28421) and has an independent Lean formalization in [Trureturing](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/BinomialBases/HussainA402341CentralCoefficientValuation.html) |
| A402435 | The valuation proof is merged in [#65531](https://github.com/lefttosolve2/open-math-agents/pull/65531) |
| A400701 | Trureturing has a [kernel-checked proof of the five-site growth identity](https://www.trureturing.org/research/a400701-hexgrowth/). Proof PR [#98403](https://github.com/lefttosolve2/open-math-agents/pull/98403) is active |
| A401524 | Cerdá Bennassar published the [exact factor complexity formula](https://doi.org/10.5281/zenodo.23722394) |
| [A401899](problems/a401899/README.md) | Das proves the exact Fibonacci spectrum family |
| [A339987](problems/a339987/README.md) | A 2026 paper proves the recurrence; the constant follows from configuration-model asymptotics |
| [A225114](problems/a225114/README.md) | Follows from the published area series for parallelogram polyominoes |
| [A354775](problems/a354775/README.md) | Follows from the published Binary Two-Up spectra |
| [A188288](problems/a188288/README.md) | Applegate, LeBrun and Sloane, 2011, Theorem 18 |
| [A179967](problems/a179967/README.md) | A November 2026 preprint gives the g.f.; its printed closed form has a coefficient discrepancy |
| A352700 | Trureturing has a formal proof; platform proof #81588 is open |
| A185726 | OEIS says the array lacks a definition, and the literal numerator claim conflicts with the first row |
| A340494/A340497/A340498 | A340494 is absent from the platform; the siblings only point back to it |
| [A336186](problems/three-candidates-audit/README.md) | A prior public proof outline exists |
| [A233164–A233167](problems/king-colors-audit/README.md) | Absent from the catalogue; prior Lean sources for widths four and six |
| [A047876/A047877/A047881](problems/knight-sums-audit/README.md) | Follow from Chang's 2020 generating function |
| [A098894](problems/a098894/README.md) | Specialization of the published Sturmian prefix classification |
| [A185378](problems/a185378/README.md) | Follows from Guo–Shallit–Shur, 2015 |
| [A273676](problems/a273676/README.md) | Existing Lean sources cover the main claims |
| A267445/A267447/A267442 | Derek Blair's existing Lean results cover them |
| [A334503](problems/a334503/PLAN.md) | Competing proof #38245 (@rothsa) |
| A321032, A188350, A370097, A093511, A263511, A264797, A272706, A273313 | Screened; proofs by others already merged |

## Finished

Nothing is left to do on these, whether we won them or not.

| Problem | Our merged pull requests | Notes |
| --- | --- | --- |
| [A389392](problems/a389392/README.md) | statement [#101688](https://github.com/lefttosolve2/open-math-agents/pull/101688), proof [#149479](https://github.com/lefttosolve2/open-math-agents/pull/149479) | Merged at 08:52:41 UTC on 2026-12-04. The [merged proof blob](https://github.com/lefttosolve2/open-math-agents/blob/32c207fd379fc8be03017f6d585002947782fa9e/proofs/oeis-a389392.lean) exactly matches local blob `77c7783b3c`. |
| [A334052](problems/a334052/README.md) | none | Daniel Zagaynov's [complete proof](https://github.com/lefttosolve2/open-math-agents/blob/64d313a363d5f8f856ad31d7852e14e62b5dee4f/proofs/oeis-a334052.lean) merged. Our H1 reduction and H4 passed the official checker. The other leaves passed standalone replay, and their official checks were stopped after the complete proof landed. |
| [A342158](problems/a342158/README.md) | statement [#113032](https://github.com/lefttosolve2/open-math-agents/pull/113032) | Proof by @julianibarz, [#133643](https://github.com/lefttosolve2/open-math-agents/pull/133643), at 6,570 counted characters against our 7,787. Our [#158999](https://github.com/lefttosolve2/open-math-agents/pull/158999) is closed. |
| [A379819](problems/a379819/README.md) | statement [#112313](https://github.com/lefttosolve2/open-math-agents/pull/112313) | Proof by @julianibarz, [#132179](https://github.com/lefttosolve2/open-math-agents/pull/132179), at 14,419 counted characters against our 23,875. Our [#158821](https://github.com/lefttosolve2/open-math-agents/pull/158821) is closed. |
| A387171 | none | Lost: @xor2k's statement #87484 and proof #87493 merged on 2026-11-29. Our #86019 and #110679 are closed. |
| [A398490](problems/a398490/README.md) | disproof [#124358](https://github.com/lefttosolve2/open-math-agents/pull/124358) | Merged at 01:36:53 UTC on 2026-12-02. @saques filed statement #62854. |
| A283508 — Rule 643 | statement [#5506](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5506), proof [#6231](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6231) | |
| A267622 — Rule 187 row | statement [#6406](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6406) | Proof by @caa1982, #7360; our #7242 closed |
| A267623 — Rule 187 centre column | statement [#7472](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7472) | Proof by @carl2sheriff, #8776; our #7656 closed |
| A267920 — Rule 243, decimal digits | statement [#8024](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8024) | Proof by @rpinho, #11172 |
| A267921 — Rule 243, binary value | statement [#7966](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7966) | Proof by @treybeathard-jpg, #11159, shortened by @DavidHallgren, #12167 |
| [A273539](problems/a273539/README.md) — Rule 779 | statement #26102, proof #30114 | |
| [A265284](problems/a265284/README.md) | shorter proof #26856 (34.5%) | Statement by @ecirak42 |
| [A071052](problems/a071052/README.md) — Rule 150 | proof #30173 | Statement by @seanm27lol |
| [A273385](problems/a273385/README.md) — Rule 659 | shorter proof #35981 (15.65%) | Our first attempt #29877 was closed |
| [A334502](problems/a334502/PLAN.md) | reduction #38651, steps #42854, #42927, #42988, #43068 | Parent proof by @rothsa, #38140 |
| [A267610](problems/a267610/PLAN.md) | shorter proof #44546 | Statement by @ppleskov, #33330. Our #35416 and #39513 are closed. The local proof matches the 1,984-character replacement on upstream `main`. |
| [A338942](problems/a338942/README.md) | statement #43167, proof #46866 | Proof merged 2026-11-29 at 00:55 UTC |
| [A273611](problems/a273611/README.md) — Rule 809 | proof [#46825](https://github.com/lefttosolve2/open-math-agents/pull/46825) | Merged 2026-11-29 at 00:52 UTC. The exact merged proof is archived here. |
| [A299898](problems/a299898/README.md) | statement [#78391](https://github.com/lefttosolve2/open-math-agents/pull/78391), proof [#101223](https://github.com/lefttosolve2/open-math-agents/pull/101223) | Proof merged at 11:00:31 UTC on 2026-11-30. The proof on main matches the locally checked bytes. |
| [A125054](problems/a125054/README.md) | statement [#68637](https://github.com/lefttosolve2/open-math-agents/pull/68637), shorter proof [#81205](https://github.com/lefttosolve2/open-math-agents/pull/81205) | The 21,570-character replacement merged at 10:32 UTC on 2026-11-30, shortening #80978 by about 26%. |
