# Proof handoff

Read [GOAL](GOAL.md) and run `python3 scripts/status.py --local-only`. Keep this page to the current proof, next independent action and blockers. [Filing inventory](filings.json) holds checked files, receipt and PR numbers, competition, permission, platform state and deadlines. Run `python3 scripts/inventory.py list` for the live local view.

On 2026-12-12 the user authorized single-file PRs against `lefttosolve2/open-math-agents` main for all verified, unopposed site receipts. Recheck competition immediately before sending. Keep opposed paths on hold.

[Upstream’s merger configuration](https://github.com/lefttosolve2/open-math-agents/blob/830ad1cf0ca5d92d1377fc37ce8ec626bfef80c0/.github/merger-workers) requests 27 slots until February 5, 2027 at 22:00 UTC, subject to runner limits. Verified December 30.

<!-- filing-inventory -->

## Waiting on the platform

[Erdős 366](problems/Erdos366.erdos_366/README.md) has a published negative answer. I verified the implication and reran the 81-bit search in both directions. Recheck the root once the desk’s accepted-proof list refreshes.

[A373867](problems/a373867/README.md) follows from Pham’s classification. Lean checks the quantifiers, both exterior bounds and the exceptional triples. GMP checked all 80,901 pairs. Recheck the root once the desk’s accepted-proof list refreshes.

[MO 432432](problems/mo-432432/README.md) follows from the published cube-full gap bound. Lean’s kernel checked both signs over the entire remaining range. The spectral estimate is an external input. Recheck the root once the desk’s accepted-proof list refreshes.

[A109095](problems/a109095/README.md) follows from either Mahajan or Banthia. The two-factor classification excludes 1 and 2. Recheck the root once the desk’s accepted-proof list refreshes.

[A001013](problems/a001013/README.md) is equivalent to A034878 by a separate unconditional Lean proof. Check the desk for both forms after refresh, respecting any new cross-link or review hold.

[A034878](problems/a034878/README.md) follows from Banthia's classification. Lean checks the repeated-index equivalence and all three exceptions. Recheck the root once the desk’s accepted-proof list refreshes.

[A399970](problems/a399970/README.md) matches Dujella, Kazalicki and Slijepčević’s Theorem 1.1. All 1,984 block records passed verification. Lean separates all 24 exceptional comparisons modulo 17. Recheck the root once the desk’s accepted-proof list refreshes.

[A323381](problems/a323381/README.md) matches Pham's Theorem 1.3(a). The Lean check covers the rounding gap in Rouse's bound. Recheck the root once the desk's accepted-proof list refreshes.

[A075127](problems/a075127/README.md) follows from the December 25 draft and independently from Liu's Theorem 1.1 with the merged results. Recheck only the root after the desk's accepted-proof list refreshes. Both remaining branches already have reports.

[Fatou’s conjecture](problems/wp-fatou-conjecture/README.md) follows from Jaswal’s interior assertion and the merged openness proof. Recheck the full-plane root when the desk refreshes.

[BBMXZ Conjecture 1.1](problems/Arxiv.2501.03234.conjecture_1_1/README.md) follows from the same theorem. Lean checks the extra odd primes 3 and 5. Recheck this separate root before reporting.

[Theta sum R1.H1](problems/theta-sum-odd-part-positive-for-every-modulus/README.md) matches Renneson’s theorem. Recheck the prime step after the solved list refreshes. The composite step remains open.

[A272575 R1.H1](problems/a272575/README.md) follows from Luca and Patel’s Theorem 1. Check for an unopposed report once the desk catches up. The full problem still depends on H3.

[A272575 R1.H2](problems/a272575/README.md) follows from Bugeaud, Mignotte and Siksek’s Theorem 1. Check this step separately after refresh.

[A003273](problems/a003273/README.md) matches Tariolle’s two unconditional converses. Recheck the desk after refresh for the root only. The asymptotic question is outside the formal target.

[A273929](problems/a273929/README.md) is equivalent to A274043, with explicit positivity. Recheck the separate root for a publication report after the same desk refresh.

[A274043](problems/a274043/README.md) matches Gao’s verified residue theorem and separately Tunnell’s criterion. Recheck the root once the desk’s solved list refreshes. Avoid a duplicate report on R1.H2.

[A282342 R2.H2](problems/a282342/README.md) follows from Lehmann’s explicit bound after checking the August correction and exact ceiling. Check the desk after its solved list refreshes. Report only H2 if still available and unopposed.

[Seven OEIS parity reviews](reviews/2026-12-31-parity.md#review-filings) each have a Lean disproof, an upstream issue and a verified failure log entry. The seven root questions remain open.

[Wijaya’s A061220 theorem](problems/a061220/README.md) passed all seven replays and a Lean comparison in both directions. Check again once the desk’s solved list refreshes. Report only if still available and unopposed.

[A290349](problems/a290349/README.md) follows from Prizmic’s two conclusions and Tariolle’s verified Tunnell converses. Check again once the desk’s solved list refreshes. Report only if still available and unopposed.

[Lim’s class-number conjecture](problems/unitriangular-conjugacy-class-asymptotics/README.md) matches [Ercan’s Theorem C](https://hexagonmath.org/pdf/2612.11741v1#page=9) dated December 30. Rechecked the source, root and queue at 00:05 UTC on December 31. Check again once the desk’s solved list refreshes. Report only if still available and unopposed.

[32 distinct assignments](reviews/2026-12-30-desk.md) failed with Cloudflare error 1102. The checked [A381616](problems/a381616/README.md#prime-runs-from-344-through-752) and [A218656](problems/a218656/README.md#a-faster-check-for-190000-through-199999) proofs both landed. Other failures cover [A129759 correction 2](problems/a129759-c2/README.md), [A365740](problems/a365740/README.md), [A345647 R1.H1](problems/a345647/README.md), [Erdős 887 (ii) R2.H2](problems/erdos887/README.md), [fractional Sobolev stability R1.H2](problems/arxiv-2308.16794/README.md), [Green 41 R2.H2](problems/green41/README.md), the conditional result for [MO 222646 R1.H2](problems/mo-222646/README.md), [MO 337031 R1.H2](problems/mo-337031-c2/README.md), [Erdős 789 R2.H2](problems/erdos789/README.md), [Sun’s corrected LCM question and R1.H1](problems/mo-507228-c2/README.md) and [Erdős 373, R2.H2](problems/erdos373/README.md). Keep the verified comparisons for these and [A145606](problems/a145606-c2/README.md) and [A181471](problems/a181471-c2/README.md). No desk reports were sent for the affected IDs. Do not repeat the assignment requests.

[MO 222130](problems/abc-uniform/README.md#smooth-summands) has all 24 files on main, including [#165560](https://lefttosolve.com/r/165560). The 23-point display is provisional. The root has a separate report.

[Merikoski bounded gaps](problems/erdos5/README.md#eight-points-on-hold) is complete on main. The site credits [#165306](https://lefttosolve.com/r/165306) to @ddanila with eight points on hold. [H2](https://lefttosolve.com/api/problems/Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H2) now shows solved. Track the [evidence on #244083](https://github.com/lefttosolve2/open-math-agents/issues/244083#issuecomment-8177783459).

[A308247](problems/a308247/README.md#replacement-submitted-on-december-29) is complete via [@Cameron-Lyons’s #164464](https://lefttosolve.com/r/164464). After [#164800](https://lefttosolve.com/r/164800) was rejected, we restored the three required headers and checked the corrected bytes. [Our authorized replacement #172554](https://lefttosolve.com/r/172554) [landed](https://github.com/lefttosolve2/open-math-agents/commit/8fde1152c34bc262cdd227f4f00f91877e766f13). It is 32.89% shorter by the official measure. First-solve credit stays with the original solver.

[Credit report #392078](https://github.com/lefttosolve2/open-math-agents/issues/392078) requests reconciliation of ten landed proofs with no public credit record. Of the seven landed proofs from Sent, [six have now passed their parent’s 48-hour mark](reviews/2026-12-27-credits.md#december-29-at-0507-utc) without a public record. One of those six is in the report. Check for a response before any further action.

[Five submissions for positive-point steps](reviews/2026-12-27-five-proofs.md) are complete. [All 64 files](reviews/2026-12-27-five-proofs.tsv) matched [main](https://github.com/lefttosolve2/open-math-agents/tree/4ec10fff79120b9f65fcc462b7819b64772f6547). The public list still had no entry for our 23 receipts at 06:33 UTC on December 31. The 48-hour delays have elapsed. Thirteen proof steps show registration dates and five still have none. The [uniform abc bound](problems/abc-uniform/README.md#all-23-files-on-main) has a provisional price. Its parent reached 48 hours at 04:57:35 UTC on December 29. Watch for step registration and credit.

[Constant 14, upper bound 229](problems/constant14/README.md#upper-bound-229) has [all eleven required files on main](PLAN-finished.md#constant-14-upper-bound-229-completed). The site lists four new steps at five points each. The initial delay ended December 30 at 03:13:11 UTC.

[Constant 14, upper bound 432](problems/constant14/README.md#upper-bound-432) has [all fourteen required files on main](PLAN-finished.md#constant-14-upper-bound-432-completed). The halting proof landed in [#159671](https://lefttosolve.com/r/159671). The outer threshold passed on December 29 at 21:24:46 UTC and the inner threshold on December 30 at 02:49:46 UTC.

[Constant 14, exactly 748 states over ZF](problems/constant14/README.md#exactly-748-states-over-zf) has all eleven R1 files on main. [#173410](https://lefttosolve.com/r/173410) [landed](https://github.com/lefttosolve2/open-math-agents/commit/e2463dc2f02f4d559ec544215d57a6246d7fa82e). The [step record](https://lefttosolve.com/api/problems/Constant14.c14_le_748.R1.H3) now names @ddanila with zero points awarded. The [profile and scoring replay](reviews/2026-12-30-escrow/constant14.md) confirm nine points on hold for H3 and one for the [December 9 proof](reviews/2026-12-29-december-9.md).

[Constant 14, upper bound 748](problems/constant14/README.md#upper-bound-748) has [all nine required files on main](PLAN-finished.md#constant-14-upper-bound-748-completed). The initial delay ended December 30 at 00:04:44 UTC.

[Erdős 5](PLAN-finished.md#december-28-erdős-5-measure-bound) has all seven route files on main. The four proofs for the one-eighth measure bound each have a registered price of two points. The initial delay ended December 29 at 22:58:34 UTC.

[A218656](problems/a218656/README.md#a-faster-check-for-190000-through-199999) has all 49 files on [main](https://github.com/lefttosolve2/open-math-agents/tree/c82bb4df9e6aec1440b91a407729b1604049bca1). The 20 current receipts have landed, including [#178143](https://lefttosolve.com/r/178143) and [#183223](https://lefttosolve.com/r/183223) for 180000–199999. Both earlier versions timed out twice. The reader verified all 200,000 inputs from 100000 through 299999 including [4,000 from @survexman](problems/a218656/README.md#replay-through-299999). The unbounded question remains open.

[A381616](problems/a381616/README.md#prime-runs-from-344-through-752) [landed at 09:09 UTC](https://github.com/lefttosolve2/open-math-agents/commit/89b124248168592c2f29a83c2a632f314b9b8670) on December 30. The [site](https://lefttosolve.com/api/problems/oeis-a381616.R1.H2.R1.H2.R1.H1) confirms the merge of [#181536](https://lefttosolve.com/r/181536) and shows credit pending for the three-point step. The proof covers lengths 344–752. [Every length above 686](https://lefttosolve.com/p/oeis-a381616.R1.H2.R1.H2.R1.H2) remains an unbounded requirement for the [eleven December 9 holds](reviews/2026-12-30-holds.md).

[Audit of the 21 Sent entries](reviews/2026-12-27-sent.md) found seven landed receipts, four PRs already covered on main and ten MathOverflow proofs on statement review hold. Closed the four obsolete PRs and the separately rejected #305479 after owner approval. The ten held PRs have passing checks. [All four corrected statements](reviews/2026-12-27-sent.md#all-four-corrected-versions-now-have-proofs) have separate IDs and solutions on main. The original PRs keep their existing targets. The [December 9 audit](reviews/2026-12-29-december-9.md) traces all 38 PRs, 17 UTC receipt decisions and 41 dated credits. The [December 30 replay](reviews/2026-12-30-holds.md) traces 64 held points on 25 of those credits through the 89 required steps.

[Filing order](reviews/2026-12-29-filing-order.md) covers six earlier PRs and three earlier site receipts. All nine passed replay and [went to the maintainers](https://github.com/lefttosolve2/open-math-agents/issues/240969#issuecomment-8233435751) on December 30. Keep the existing solutions and credit intact. Do not resubmit.

[A249609 landed](PLAN-finished.md#december-27-a249609) for the 22 representatives on the progression starting at 135545. The [December 26–27 group](PLAN-finished.md#december-27-filing-summary) has all 56 files on main.

[The shorter A249609 proof](problems/a249609/README.md#attribution-repair) [#164500](https://lefttosolve.com/r/164500) landed at 08:10 UTC. [The original proof](https://lefttosolve.com/r/154313) keeps the first-solve point.

[A366021](PLAN-finished.md#december-27-a366021) landed by 07:01 UTC. The checked prefix of 143,393 terms contains every positive integer through 310.

[A231577](problems/a231577/README.md#checking-coverage-and-delivery) has all 16 files for 20005 through 100000 on main. [#151343](https://lefttosolve.com/r/151343) earned one point. The final three exceptions in [#166954](https://lefttosolve.com/r/166954) landed at 15:46 UTC. Their credit is pending. The tail above 100000 remains open.

[The central trinomial band and sign matrix proofs landed](PLAN-finished.md#december-27-central-trinomial-band-and-sign-matrices) by 06:25 UTC on December 27.

[The seventh matchstick proof and second central trinomial interval landed](PLAN-finished.md#december-27-matchsticks-and-central-trinomial-coefficients) by 04:55 UTC on December 27.

[Eight more proofs landed](PLAN-finished.md#december-26-eight-more-landings) by 21:28 UTC. [Both A318988 proofs landed](PLAN-finished.md#december-26-a318988-classifications) by 20:05 UTC. [Two more leaves landed](PLAN-finished.md#december-26-evening-landings) by 18:04 UTC on December 26. The [first five](PLAN-finished.md#december-26-proof-landings) include both children of the A343087 factorial bound through 512. [A054978](PLAN-finished.md#december-26-lucky-number-proof) also landed and earned four points on December 30. The [22:37 UTC check](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c) confirmed that [seven more proofs landed](PLAN-finished.md#december-26-seven-more-landings). [A245211 landed](PLAN-finished.md#december-26-a245211) by 23:00 UTC. [A000959 landed](PLAN-finished.md#december-26-a000959) by 23:20 UTC, bringing the December 26 count to 27 landed steps and one queued. All ten standalone MathOverflow PRs remain open with passing checks. Their old receipts were rejected, nine for earlier PRs and one after a timeout. Do not resubmit. [Main at 559faecd7990](PLAN-finished.md#december-26-reconciliation) contains 29 matching and 53 different files from the ledger. This includes the files for #309341, #280391 and #312805 even though all three PRs remain open.

Use the [filing workflow](RUNBOOK.md#filings) to update the inventory. Keep pending writes with one owner. Reconcile a timed-out write before attempting another.

Staged submissions whose watchers file them at the merge.

| Problem | Staged file | Waiting for |
| --- | --- | --- |

## Checked, not filed

[A382261 R1.H2](problems/a382261/README.md#published-proof-of-the-band-step) follows from Matomäki’s Lemma 10 in Ashtekar and Kapre’s Lean proof. The December 29 assignment returned HTTP 503 at 18:12 UTC. No H2 report was sent. Do not retry the assignment.

[A344728](problems/a344728/README.md) passed the official checker locally in two independent single-file runs, one for the root and one for R2.H2. The original proof is Robert Leshner's. His project fork is ineligible as an external publication. [The author has the packaging instructions](https://github.com/lefttosolve2/open-math-agents/pull/98445#issuecomment-8233434777). Leave submission to him.

[A077510](problems/a077510/README.md) follows from the published prime-gap bound. The root was already under review. R1 returned HTTP 503 on December 29. [The later R2 interval](problems/a077510/README.md#the-separate-r2-short-interval-step) matches Dusart’s result, but the desk returned HTTP 404 on December 30. Neither request produced an assignment or a step report.

[Ari’s published proof](problems/a272615/README.md#published-proof-of-the-shifted-case) covers A272615 R1.H2. The desk returned an unreadable assignment, so no report was sent. The [diagonal error](https://github.com/lefttosolve2/open-math-agents/issues/384994) affects the later split.

The [review register](https://lefttosolve.com/api/solved-elsewhere) matched [all 72 publication reports](reviews/2026-12-28-reports.md) at 07:15 UTC on December 31, including [A389335](problems/a389335/README.md) and [MO 437008](problems/mo-437008/README.md). Count these separately from Lean submissions.

[A321883](problems/a321883/README.md) has a published proof of the obstruction in R1.H1.R1.H1. The assignment returned 404 with no lease at 21:12 UTC on December 28. No new report was sent. The original root report remains separate.

[A342070, A342071 and A342839](problems/a342071/README.md) have a common mathematical proof. Lean verifies the comparison for all k ≥ 4000000 assuming Dusart's theta estimate. A Python sieve verifies the finite prefixes. The missing formal estimate blocks a site filing. [Desk note 3227637](problems/a342070/README.md#december-27-report) reports the published estimate for A342070 R2.H1. A separate [lower bound fails at 88784](problems/a342071/README.md#a-counterexample-to-a-different-lower-bound) in A342071 R1 and A342839 R1.

[The December 29 review of 20 checked entries](reviews/2026-12-29-parents.md) found eleven waiting on six other contributors’ batches. [All six remain open](reviews/2026-12-30-batches.md#why-the-batch-can-still-wait). Each has more files than the two-file priority limit. A219960 has a different H1 on main. [MO 370559](problems/mo-370559/README.md#statement-review-on-december-29) is under [review #352500](https://github.com/lefttosolve2/open-math-agents/issues/352500). Reassess the scope as well as the universe levels before any filing. Keep reductions on hold until every child has a route. See [filings.json](filings.json) for each dependency.

The [December 20 review](PARKED.md#december-20-closure-review) rechecked 16 files with the stock checker against main `fc04347e45de` and staged dependencies. All passed. Each tree still has an unbounded case. Keep all five on hold. The second round verified new Lean results for all five. Prioritize [A300362](problems/a300362/README.md#two-independently-varying-roots) if a uniform representation argument becomes available.

[Erdős 263(i)](problems/erdos263/README.md#the-logarithmic-endpoint) now has a Lean proof of the logarithmic criterion. [Growing intervals](problems/erdos263/Growing.md) extends it on paper. [Near-doubling](problems/erdos263/Growth.md) gives a new Lean criterion at strict future minima. [Fixed rational tails](problems/erdos263/Fixed.md) excludes eventual upward jumps bounded by two. [Large last exits](problems/erdos263/Mass.md) gives a summability criterion without a jump cap. Target sublogarithmic growth of the selected relative jumps on a fixed rational orbit, or force comparable prefix primes above the square-root cutoff under a three-unit cap. The unrestricted case has no complete route. A [different split landed](PLAN-finished.md#december-27-erdős-263-superseded-split) at the staged path. The previous [discovery round](CANDIDATES-dropped.md#december-20-fourth-round) produced no qualifying candidate.

The December 27 06:02 UTC [site query](https://lefttosolve.com/api/problems?kind=open&unsolved=1&sort=easiest&limit=200) returned 16,971 distinct open problems. Since 04:00 UTC, 45 left that list and 17 joined it. Of the 16,971, 6,217 already have direct proof files in [the upstream snapshot](https://github.com/lefttosolve2/open-math-agents/tree/5efa4e1d792138e18bda8ee0614559fd4e23ad45), including 12 additions. Another 33 have complete reduction trees in the local index. Check each target and its competition before proving.

[A291438 H1](problems/a291438/README.md) is covered on main under the expected parent from [#216190](https://github.com/lefttosolve2/open-math-agents/pull/216190). The remaining minimality range starts at 1,000.

[A327977 H2](proofs/oeis-a327977.R1.H2.lean) passed the official checker against [#255439](https://github.com/lefttosolve2/open-math-agents/pull/255439). This checkout owns filing after R1 lands. Recheck the parent blob and competing proofs first. [H1](problems/a327977/README.md) is equivalent to unbounded prime factors occurring exactly once.

[A373443 grid](problems/a373443/README.md#eight-counterexamples-to-the-bounded-grid) has eight Lean-checked counterexamples. [Review #384723](https://github.com/lefttosolve2/open-math-agents/issues/384723) concerns H1 of the newer R2 branch. The parent has two additional prime tests.

[A373443](problems/a373443/README.md) parent #295462 merged. [The practical lift misses infinitely many inputs](problems/a373443/README.md#why-the-current-lifts-leave-infinitely-many-inputs). A different [split by length](PLAN-finished.md#december-27-a205989-prerequisite-change) landed. The four local files on that route have been retired. The modulo 5 proof and the modulo 7 prime-pair certificates leave residues 2, 4, 5 and 6 modulo 7. A different large-square reduction landed. The [near-square bound](problems/a373443/Coverage.lean) improves the cutoff for small auxiliary primes but leaves both multiplicities. Recheck competition and prerequisites separately before filing. Use `MIMALLOC_PURGE_DELAY=0` for the larger certificate.

[A327859](problems/a327859/README.md) has a second-digit reduction in [#295393](https://github.com/lefttosolve2/open-math-agents/pull/295393). CI passed. The repeated-prime case now requires q ≥ 241 or a larger prime factor. Both branches remain open.

[A205989](problems/a205989/README.md) parent #295345 merged. [#307661](https://github.com/lefttosolve2/open-math-agents/pull/307661) covers the exact long division path. A different [split by length](PLAN-finished.md#december-27-a205989-prerequisite-change) landed. The four local files on that route have been retired. The [finite tests](problems/a205989/README.md#staged-reduction-to-finite-residue-tests) leave the first candidate prime bound and the exclusion for lengths above 100. The [mixed-power cover](problems/a205989/MixedCover.lean) gives k < 8.8N there. [Ridout’s theorem](problems/a205989/README.md#restricting-higher-powers-below-twice-the-block-count) gives no effective cutoff.

Record a prerequisite, checked blob, evidence and next UTC check in the inventory. Keep a linked proof or problem note.

[A320722](problems/a320722/README.md) has a checked five-exponent count. R1 merged. A different H1 proof landed. H2 asks for a uniform exponent bound at persistence nine.

[A371511](problems/a371511/README.md) has a checked sharp digit-sum bound. R1 merged. A competing proof covers the checked step on main. The [H2 reduction](problems/a371511/README.md#comparing-prefixes) proves bases 4–6 and leaves two prime existence bounds. [Lean verifies the original claim through base 50](problems/a371511/README.md#the-original-digit-sum-for-bases-4-through-50). [Uniform sieve](problems/a371511/README.md#a-bound-independent-of-prime-sizes) excludes any bounded number of primes, even chosen after the base.

[A227627](problems/a227627/README.md) has a checked reduction and an exact characterization of the divisors supported on new primes. R1 merged. A different H1 proof landed. H2 remains open.

[A307734](problems/a307734/README.md) R1 merged in #282530. A competing proof covers the checked step on main. H2 asks for unbounded factorial depths.

[A015827](problems/a015827/README.md) R1 merged in [#282301](https://github.com/lefttosolve2/open-math-agents/pull/282301). A competing proof covers the checked step on main. H2 asks for unbounded prime pairs on the three lines.

[A070993](problems/a070993/README.md) has checked two-sided bounds for arbitrary Collatz trajectories reaching the next integer. R1 merged. A competing proof covers the checked step on main. H2 asks for a uniform bound on odd steps to a hit.

[A278919](problems/a278919/README.md) has a checked proof of finiteness for fixed divisor and prime-factor counts. R1 merged. H1 is in [PR #295531](https://github.com/lefttosolve2/open-math-agents/pull/295531). [PR #301553](https://github.com/lefttosolve2/open-math-agents/pull/301553) reduces H2 to bounds on the cofactor divisor count and the distinct primes of k−2. [Powers of two](problems/a278919/README.md#powers-of-two) are classified. [Parity](problems/a278919/README.md#parity-and-the-prime-count) controls both the shape of k−1 and the prime count of k−2. [Odd prime powers](problems/a278919/README.md#odd-prime-powers) require a squarefree repunit.

[A300362](problems/a300362/README.md) parents #281437 and #295198 merged. H1 is covered on main. A different rotation step landed. The [sector reduction](reductions/oeis-a300362.R1.H2.R1.H2.R1.lean) and its H1 leave central slopes, primes 7 modulo 8, other prime-square families and squarefree indices. [Both reflected families](problems/a300362/README.md#infinitely-many-squarefree-indices-in-both-reflected-families) cover infinitely many squarefree inputs but miss primes congruent to 1 modulo 17. A [new reflection](problems/a300362/SecondReflection.lean) reaches that class, including 914737.

[MO 315770](problems/mo-315770/README.md) has a checked lcm identity. [Issue #416043](https://github.com/lefttosolve2/open-math-agents/issues/416043) tracks the two missing registrations. Parent #281305 merged. R3.H1 is covered on main. [Two simultaneous tests](problems/mo-315770/Cube.lean) prove H2 for every prime cube cofactor. [Three tests](problems/mo-315770/Fourth.lean) exclude fourth powers in the [submitted reduction](https://lefttosolve.com/r/101564). The [window bound](problems/mo-315770/README.md#a-uniform-cutoff-for-prime-powers) leaves e ≥ 5 with p⁴ < q^(3e), plus mixed cofactors.

[MO 315770 two-prime case](problems/mo-315770/README.md) has a merged reduction in #284592. H1 is in [PR #296284](https://github.com/lefttosolve2/open-math-agents/pull/296284), receipt #98450.

[MO 315770 four-prime case](problems/mo-315770/README.md#four-distinct-primes) depends on the [residue test](problems/mo-315770/README.md#a-necessary-condition-for-larger-supports). The [five-prime test](problems/mo-315770/README.md#five-primes-with-only-the-largest-repeated) allows the largest prime to repeat. The [last-denominator test](problems/mo-315770/LargePrime.lean) works across support sizes but leaves smooth values and one cancellation family. Different files now occupy both paths.

[A327975](problems/a327975/README.md) has a checked sharp inverse bound. Parent #276965 merged. A competing H1 landed. H2 asks for first exits at every height.

[A263267](problems/a263267/README.md) has a checked divisor bound. Parent #276884 merged. A competing H1 landed. H2 asks for unbounded common ancestors.

[A189760](problems/a189760/README.md) R1 merged. A different H1 proof landed. H2 remains open.

[A338929](problems/a338929/README.md) has a merged reduction. A competing H1 merged in [#282361](https://github.com/lefttosolve2/open-math-agents/pull/282361). The new index criterion merged in [#287662](https://github.com/lefttosolve2/open-math-agents/pull/287662). A competing admissibility proof landed. Infinitude remains open.

[MO 181683](problems/mo-181683/README.md) has four bounds in the staged proof and separate Lean proofs giving d = O(h^(10/7)) and excluding neighborhoods of every rational slope with denominator below d. This checkout owns the reduction after [#243512](https://github.com/lefttosolve2/open-math-agents/pull/243512) lands and H1 after the reduction lands. H2 remains open.

[MO 206188](problems/mo-206188/README.md) has both #284841 and #285004 on main. The simple-section reduction still needs cyclic and noncyclic outer quotient cases.

[A253897](problems/a253897/README.md) has a merged reduction. A competing H1 landed. The local equivalence with A252984 is proved.

[A266003](problems/a266003/README.md) has a merged reduction. A competing H1 landed. The merged H2 reduction proves a uniform denominator bound. Prime descent remains open.

[A266314](problems/a266314/README.md) has a merged R1. Competing proofs landed for H1 and H2. The merged H3 reduction needs two prime-value results.

[A369228](problems/a369228/README.md) has a merged R1. A different H1 proof landed. The merged Fourier reduction leaves a mean-deviation bound and a bound on negative Fourier contributions open.

[A074636](problems/a074636/README.md) has a checked proof of the local escape estimate. Parent #279423 and the competing H1 [#292481](https://github.com/lefttosolve2/open-math-agents/pull/292481) merged. H2 asks for one block with few large excursions per start. The local theorem `inner_block` forces a small state in every late block. A new approach would need to exclude nonzero small states throughout one such block.

[A280074](problems/a280074/README.md) has checked proofs of a mixed eight-run and an eighth-power exclusion. Parent #279781 merged. H2 landed in [#292907](https://github.com/lefttosolve2/open-math-agents/pull/292907). A different H1 proof landed. The local fourth-power search leaves the cube case computationally. H3 still needs both Lean proofs.

[A255833](problems/a255833/README.md) has a quartic two-step forcing bound. R2 and a different proof of H1 landed. H2 asks for unbounded factor counts in prefixes without stalls.

[A210452](problems/a210452/README.md) reduces the tail to covering primes by divisor-sum intervals. R1.H2.R1 merged. A competing proof covers the checked step on main. H2 remains open.

[A373623](problems/a373623/README.md) [PR #283900](https://github.com/lefttosolve2/open-math-agents/pull/283900) merged. H1 passed the official checker again. A different H1 proof landed. H2 asks for arbitrarily large successful powers.

[A344338](problems/a344338/README.md) has a merged first-crossing reduction in [#287655](https://github.com/lefttosolve2/open-math-agents/pull/287655). Lean now covers n ≥ 11 through 10²⁷. Exponents 4–10 still need certificates.

[A095259](problems/a095259/README.md) has a merged growth reduction under [receipt 95150](https://lefttosolve.com/r/95150). Both estimates remain open. A missing value forces arbitrarily late exceptional pairs evading three cofactor tests.

## In progress

[Cubic planar graphs below order 34](problems/arxiv-2610.21210/README.md) match Holton and McKay’s Theorem 1.1. Recheck R1.H2.R1.H1 after the desk’s solved list refreshes. Leave the noncubic step open.

[Erdős 322 R2.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/issues/409019), [Erdős 789 R2.H2](https://github.com/lefttosolve2/open-math-agents/issues/408565) and [A048820](problems/a048820/README.md) are in false-step review. Screen newly available roots and complete routes with one proof left.

For one active proof use `**Problem — remaining obligation.** Timer: proofs/target.lean` followed by a link to the problem notes. The target must match the active clock. Record the halfway decision with `pace.py half`.

## Offline fallback

- Offline action: Rank local upstream statements and cached single-leaf routes. Verify competition online before proceeding.
- Offline inputs: `scripts/pipeline.py`, `filings.json`, `CANDIDATES.md`, `../open-math-agents/.git/HEAD`
- Offline tools: `git`, `python3`
- Offline command: `python3 scripts/pipeline.py --window --offset 4000 --limit 40`

## Finished

Keep [landed work](PLAN-finished.md), [parked obstacles](PARKED.md), [skipped paths](SKIPPED.md) and [active rivals](LEADS-ACTIVE.md) separate. Remove stale records when circumstances change. Archive detailed diagnostics in the problem notes.
