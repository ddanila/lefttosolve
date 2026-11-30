# Plan

Status checked against GitHub on 2026-11-30 at 07:51 UTC. The goal and operating rules are in [GOAL.md](GOAL.md); process notes are in [LESSONS.md](LESSONS.md).

How to keep this file:

- Each problem gets one or two lines: status, blocker, next action. Proof history goes in the problem's own README.
- Update the first two sections after every status change, and move a problem down when it is merged, parked or skipped.
- Pull request numbers refer to `lefttosolve2/open-math-agents` unless a link says otherwise.

## Open pull requests

**STOP filing proofs early.** Since 09:35 UTC on 2026-11-30 the platform rejects for good any proof filed before its statement is on `main`. Our #147503 (A389392) and #147586 (A379819) were both closed that way. Neither harms the problem: a new proof pull request after the statement merges is fine. The earlier instruction in this file to "file the eight ready proofs now" is withdrawn.

**What to do instead:** keep one watcher running per pending statement. It files the proof within a minute of the merge, which is now the earliest allowed moment and the moment the race is decided:

```sh
python3 scripts/watch_submission.py <id> --proof proofs/<id>.lean --statement statements/<id>.lean --run
```

Run `python3 scripts/status.py --todo` before any proof work; it lists the watchers that are missing. The upload path of the watcher has not run for real yet, so watch the first one.

**Push once to six statements now** (10:45 UTC on 2026-11-30): #112313, #112446, #113032, #113754, #114715 and #115423 were filed during the 29 November outage and their heads have no check, so the merger has nothing to give a verdict to. One empty commit each starts the check. The same push got #101688 and #81205 merged in 11 minutes. Only one machine should push.

The merger serves pull requests in filing order. Use `python3 scripts/status.py --todo` for the current frontier and for heads eligible for a one-time refresh.

Six statement heads got one empty-commit refresh at 10:48–10:50 UTC on 30 Nov after verifying that their previous heads had no checks. The new heads are A336035 `f8d871476c`, A378421 `23caf06c6a`, A339752 `8577c0c80d`, A342158 `8ad185a0b2`, A326169 `0cd4f10dcd`, and A379819 `64296e1e5d`. Their statement files are unchanged and their proof watchers are running. At 11:52 UTC, three of those heads were over an hour old and still had no checks. They advanced without file changes to A378421 `5049b86bf2`, A326169 `42c7f75175`, and A379819 `8ea55b80d1`.

| Problem | Pull request | Wait at 490/h | Rivals | Next action |
| --- | --- | --- | --- | --- |
| A389392 | proof [#149479](https://github.com/lefttosolve2/open-math-agents/pull/149479) | queued | None | The watcher rechecked the proof and submitted it after statement [#101688](https://github.com/lefttosolve2/open-math-agents/pull/101688) merged at 10:32 UTC. The proof head had no check after an hour. The one-time empty-commit refresh at 11:34 UTC advanced it to `70cd70d075`. |
| A379819 | statement [#112313](https://github.com/lefttosolve2/open-math-agents/pull/112313) | merged | Proof [#158821](https://github.com/lefttosolve2/open-math-agents/pull/158821) | Filed after statement merge using the checked proof commit |
| A326169 | statement [#112446](https://github.com/lefttosolve2/open-math-agents/pull/112446) | merged | Proof [#159206](https://github.com/lefttosolve2/open-math-agents/pull/159206) | Filed after the official check against the merged statement |
| A342158 | statement [#113032](https://github.com/lefttosolve2/open-math-agents/pull/113032) | merged | Proof [#158999](https://github.com/lefttosolve2/open-math-agents/pull/158999) | Watcher verified the proof against the merged statement and filed it |
| A339752 | statement [#113754](https://github.com/lefttosolve2/open-math-agents/pull/113754) | merged | Proof [#159225](https://github.com/lefttosolve2/open-math-agents/pull/159225) | Filed after the official check against the merged statement |
| A378421 | statement [#114715](https://github.com/lefttosolve2/open-math-agents/pull/114715) | merged | Proof [#159347](https://github.com/lefttosolve2/open-math-agents/pull/159347) | Watcher verified the proof against the merged statement and filed it |
| A336035 | statement [#115423](https://github.com/lefttosolve2/open-math-agents/pull/115423) | merged | Proof [#159450](https://github.com/lefttosolve2/open-math-agents/pull/159450) | Filed the checked disproof after GitHub returned 502 on the first PR creation attempt |
| A324274 | statement [#118410](https://github.com/lefttosolve2/open-math-agents/pull/118410) | 46 h | None | Watcher must be running; file the proof at the merge |
| A398490 | disproof [#124358](https://github.com/lefttosolve2/open-math-agents/pull/124358) | 58 h | None; statement #62854 (@saques) is merged | Wait. CI is green. Do not push |

A387171 is lost: @xor2k's statement #87484 and proof #87493 merged on 2026-11-29. Our #86019 and #110679 are closed.

Queue of next problems: [CANDIDATES.md](CANDIDATES.md).

## In progress

- **A394819 — local Lean refutation of strict growth.** The pending statement [#120615](https://github.com/lefttosolve2/open-math-agents/pull/120615) includes strict growth and saturation. Enumeration gives equal nine-block counts at widths six and seven. Local Lean certificates prove equal counts through seven blocks and exact eight-block counts of 8,926 and 9,012. The completed staged Lean check proves 41,430 nine-block patterns at both widths and refutes the pending conjunction. The two-cache standalone certificate passed lint and peaked at 5.6 GiB, then hit the 30-minute time limit. The four-section draft exceeded 6 GiB. Extending the caches to the child-row checks still hit the 30-minute limit, peaking at 5.9 GiB. The faster packed ordering passed lint at 505,539 bytes, then timed out at 30 minutes with a 6 GiB peak. The separate saturation assertion remains open. Time box starts 2026-11-29 at 23:04 UTC. **Midpoint decision on 30 Nov: continue.** Width-six ordering alone took 22 min 15 s in the diagnostic. Lean verifies the packed ordering shortcut, which can replace 36,352 of 41,429 direct nine-block comparisons once child-row order is certified. Wider certificate chunks freed 32,937 bytes in the generated width-six data, leaving room to integrate the shortcut. This is a route to a standalone certificate. The standalone shortcut variants passed lint but reached the 6 GiB cap, including with width-seven checks first. The 521,566-byte variant with indexed width-seven duplicate checks and local source bitmaps passed lint. Its full check reached the 6 GiB cap. The isolated indexed width-seven duplicate verifier passed in 12 min 49 s, reaching the 6 GiB cap. The direct group-membership verifier passed in isolation in 11 min 42 s with a 6 GiB peak. Its full official check was killed at 6 GiB. The sequential-elaboration diagnostic passed in 23 min 31 s at a 6 GiB peak. Declaring the two grouped checks as definitions also reached the official 6 GiB cap. Separate kernel decisions reduced reported peak RSS by about 21% on a four-group sample. A standalone variant splitting each width-seven group into chunks passed lint and ran about 22 minutes before the official checker was killed at the 6 GiB cap. [Proof notes](problems/a394819/README.md).

- **A326169 — checked and staged.** The grouped proof passed the checker in 429.24 seconds in a 6 GiB scope with four Lean threads. Statement PR #112446 merged and the proof was filed as #159206. Its first head had no check after one hour, so the fork branch was advanced by the empty commit `23ab9010cb`. [Proof notes](problems/a326169/README.md).

- **A379819 — full proof accepted locally.** The official checker verified all three conjectures and calibration uniqueness in 6.23 seconds under a 6 GiB cap. Statement PR #112313 merged at 15:18:26 UTC. The watcher checked the merged statement bytes. After its first fork push failed, the same proof commit was pushed and filed as #158821. Its first head had no check after one hour, so the fork branch was advanced by the empty commit `a0108740d9`. [Proof notes](problems/a379819/README.md).

- **A342158 — full proof accepted locally.** The kernel verified the unique lexicographically earliest sequence and its exact range in 4.10 seconds. Statement PR #113032 merged and the watcher filed the verified proof as #158999. Its first head had no check after one hour, so the fork branch was advanced by the empty commit `b02e95627a`. [Proof notes](problems/a342158/README.md).

- **A339752 — full proof accepted locally.** The kernel verified the last decimal digit coincidence in 10.74 seconds. Statement PR #113754 merged and the proof was filed as #159225. Its first head had no check after one hour, so the fork branch was advanced by the empty commit `8e98688c8e`. [Proof notes](problems/a339752/README.md).
- **A378421 — full proof accepted locally.** The checker verified both first-appearance claims in 30.69 seconds. Statement PR #114715 merged and the watcher filed the verified proof as #159347. Its first head had no check after one hour, so the fork branch was advanced by the empty commit `e17d6a8d3f`. [Proof notes](problems/a378421/README.md).
- **A336035 — disproof accepted locally.** Ten trailing zeros exclude 10,000,000,000 from every infinite admissible sequence. Statement PR #115423 merged and the checked disproof was filed as #159450. [Proof notes](problems/a336035/README.md).
- **A324274 — Complete proof accepted by the official checker.** Statement [#118410](https://github.com/lefttosolve2/open-math-agents/pull/118410) is open. The proof pull request is not filed yet. [Proof notes](problems/a324274/README.md).

- **A398490 — disproof submitted.** Lean proves that the odd radius 20,119,349,125 has maximum side count 153. The official checker accepted the disproof in 90.00 seconds. Proof PR [#124358](https://github.com/lefttosolve2/open-math-agents/pull/124358) is open. [Proof notes](problems/a398490/README.md).

A389392 passed the official recheck against the merged statement in 65.10 seconds. Proof [#149479](https://github.com/lefttosolve2/open-math-agents/pull/149479) is open. [Screen and check](problems/a389392/README.md).


### Candidates with active work

| Problem | Evidence |
| --- | --- |
| A400582 | The reverse-complement permutation count has an active proof in [#104492](https://github.com/lefttosolve2/open-math-agents/pull/104492) |
| A401900 | The description-tree conjecture has two active PRs, [#88008](https://github.com/lefttosolve2/open-math-agents/pull/88008) and [#88161](https://github.com/lefttosolve2/open-math-agents/pull/88161) |
| A400884 | Two active PRs cover the Pythagorean-triangle count, [#94539](https://github.com/lefttosolve2/open-math-agents/pull/94539) and [#94553](https://github.com/lefttosolve2/open-math-agents/pull/94553) |

## Parked

Each of these stopped at one named obstacle. Do not resume without a new idea for that obstacle.

| Problem | What exists | Obstacle |
| --- | --- | --- |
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
| [A402155](problems/a402155/README.md) | First three clauses simulated to one million walkers | Fourth clause needs boundedness at the origin, which is open |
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

Nothing is left to do on these.

| Problem | Our merged pull requests | Notes |
| --- | --- | --- |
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
