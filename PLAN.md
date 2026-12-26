# Proof handoff

Read [GOAL](GOAL.md) and run `python3 scripts/status.py --local-only`. Keep this page to the current proof, next independent action and blockers. [Filing inventory](filings.json) holds checked files, receipt and PR numbers, competition, permission, platform state and deadlines. Run `python3 scripts/inventory.py list` for the live local view.

On 2026-12-12 the user authorized single-file PRs against `lefttosolve2/open-math-agents` main for all verified, unopposed site receipts. Recheck competition immediately before sending. Keep opposed paths on hold.

Upstream configured 20 merger slots through December 22 at 22:00 UTC. Verified December 20 in `.github/merger-workers`.

<!-- filing-inventory -->

## Waiting on the platform

[MO 450427](problems/mo-450427/README.md) has [receipt #149700](https://lefttosolve.com/r/149700) for 1,136,261 endpoint pairs at even orders 8 through 300 and [receipt #149790](https://lefttosolve.com/r/149790) for 562,440 pairs at odd orders 13 through 299. The unbounded question remains open.

[A397150](problems/a397150/README.md) has [receipt #149554](https://lefttosolve.com/r/149554) for the mean Euclidean length through every row. The decimal approximation question remains open.

[A108129](problems/a108129/README.md) has receipts [#149422](https://lefttosolve.com/r/149422) and [#149428](https://lefttosolve.com/r/149428) for 126,871 prime witnesses at indices 64 through 127,332. The two intervals exclude 398 multipliers. The large-exponent cases remain open.

[A343087](problems/a343087/README.md) has verified prime witnesses for 22 through 256 ([#149199](https://lefttosolve.com/r/149199)) and 257 through 512 ([#149388](https://lefttosolve.com/r/149388)). Both receipts are queued. Together with the parent they cover the factorial bound from 4 through 512. The comparison above 512 remains open.

[A213653](problems/a213653/README.md) has two queued proofs for exponents 29 through 300. They cover one position ([#149123](https://lefttosolve.com/r/149123)) and two positions ([#149114](https://lefttosolve.com/r/149114)). The unbounded cases and the remaining decimal deficits are open.

[A241100](problems/a241100/README.md) has [receipt #148982](https://lefttosolve.com/r/148982) for 900 digit patterns at lengths 342 through 641. The unbounded case remains open.

[A365339](problems/a365339/README.md) is verified for both parities on 31,957 through 32,957. The even step has [receipt #148757](https://lefttosolve.com/r/148757). The unbounded tail remains open.

[A318988](problems/a318988/README.md) has two queued classifications. Three distinct prime factors on the right give two possible pairs ([receipt #148515](https://lefttosolve.com/r/148515)). Three on the left give one ([receipt #148560](https://lefttosolve.com/r/148560)). Larger supports remain open.

At 14:26 UTC on December 26 all ten standalone MathOverflow PRs had passing checks and earlier rivals. [Upstream main](https://github.com/lefttosolve2/open-math-agents/tree/683905627ff32a4f321f8da24f5436168c4c0f36) still lacked all 42 active paths. [Main at 559faecd7990](PLAN-finished.md#december-26-reconciliation) contains 29 matching and 53 different files from the ledger. This includes the files for #309341, #280391 and #312805 even though all three PRs remain open.

[Archived paths](PLAN-finished.md#december-20-reconciliation) include two open PRs with different proofs already on main, #187303 and #305479. Review for replacement eligibility separately.

Use the [filing workflow](RUNBOOK.md#filings) to update the inventory. Keep pending writes with one owner. Reconcile a timed-out write before attempting another.

Staged submissions whose watchers file them at the merge.

| Problem | Staged file | Waiting for |
| --- | --- | --- |

## Checked, not filed

[The even-square case up to 300](proofs/mse-1402023.R1.H1.R1.H1.R1.H2.R1.H1.lean) of [MSE 1402023](https://math.stackexchange.com/questions/1402023) passed the kernel. A second agent began the same step during verification. Hold behind [#376581](https://github.com/lefttosolve2/open-math-agents/pull/376581). The parity argument applies to every positive square.

The [A379151 cosine bound](proofs/oeis-a379151.R2.H1.R1.H1.R1.H1.lean) passed the official checker. Hold behind [#376212](https://github.com/lefttosolve2/open-math-agents/pull/376212) and [#376311](https://github.com/lefttosolve2/open-math-agents/pull/376311). The paired cosine limit and the other analytic estimates remain open.

The other 26 checked files include an incompatible A219960 parent. The landed H1 asks for a uniform bound on an ascending range, so the orbit of 101 cannot be submitted there. MO 370559 still needs the statement correction. Keep reductions on hold until every child has a route. See [filings.json](filings.json) for each dependency.

The [December 20 review](PARKED.md#december-20-closure-review) rechecked 16 files with the stock checker against main `fc04347e45de` and staged dependencies. All passed. Each tree still has an unbounded case. Keep all five on hold. The second round verified new Lean results for all five. Prioritize [A300362](problems/a300362/README.md#two-independently-varying-roots) if a uniform representation argument becomes available.

[Erdős 263(i)](problems/erdos263/README.md#the-logarithmic-endpoint) now has a Lean proof of the logarithmic criterion. [Growing intervals](problems/erdos263/Growing.md) extends it on paper. [Near-doubling](problems/erdos263/Growth.md) gives a new Lean criterion at strict future minima. [Fixed rational tails](problems/erdos263/Fixed.md) excludes eventual upward jumps bounded by two. [Large last exits](problems/erdos263/Mass.md) gives a summability criterion without a jump cap. Target sublogarithmic growth of the selected relative jumps on a fixed rational orbit, or force comparable prefix primes above the square-root cutoff under a three-unit cap. The unrestricted H2 has no complete route. The previous [discovery round](CANDIDATES-dropped.md#december-20-fourth-round) produced no qualifying candidate.

The December 26 14:31 UTC [site query](https://lefttosolve.com/api/problems?kind=open&unsolved=1&sort=easiest&limit=200) returned 17,392 distinct open, unsolved problems across all sources. The list added 13 and removed 34 since 12:30 UTC. Recheck individual paths and competition before proving.

[A291438 H1](problems/a291438/README.md) is covered on main under the expected parent from [#216190](https://github.com/lefttosolve2/open-math-agents/pull/216190). The remaining minimality range starts at 1,000.

[A327977 H2](proofs/oeis-a327977.R1.H2.lean) passed the official checker against [#255439](https://github.com/lefttosolve2/open-math-agents/pull/255439). This checkout owns filing after R1 lands. Recheck the parent blob and competing proofs first. [H1](problems/a327977/README.md) is equivalent to unbounded prime factors occurring exactly once.

[A373443](problems/a373443/README.md) parent #295462 merged. [The practical lift misses infinitely many inputs](problems/a373443/README.md#why-the-current-lifts-leave-infinitely-many-inputs). Hold both reductions. The modulo 5 proof and the modulo 7 prime-pair certificates leave residues 2, 4, 5 and 6 modulo 7. A different large-square reduction landed. The [near-square bound](problems/a373443/Coverage.lean) improves the cutoff for small auxiliary primes but leaves both multiplicities. Recheck competition and prerequisites separately before filing. Use `MIMALLOC_PURGE_DELAY=0` for the larger certificate.

[A327859](problems/a327859/README.md) has a second-digit reduction in [#295393](https://github.com/lefttosolve2/open-math-agents/pull/295393). CI passed. The repeated-prime case now requires q ≥ 241 or a larger prime factor. Both branches remain open.

[A205989](problems/a205989/README.md) parent #295345 merged. [#307661](https://github.com/lefttosolve2/open-math-agents/pull/307661) covers the exact long division path. Hold both reductions. The [finite tests](problems/a205989/README.md#staged-reduction-to-finite-residue-tests) leave the first candidate prime bound and the exclusion for lengths above 100. The [mixed-power cover](problems/a205989/MixedCover.lean) gives k < 8.8N there. [Ridout’s theorem](problems/a205989/README.md#restricting-higher-powers-below-twice-the-block-count) gives no effective cutoff.

Record a prerequisite, checked blob, evidence and next UTC check in the inventory. Keep a linked proof or problem note.

[A320722](problems/a320722/README.md) has a checked five-exponent count. R1 merged. A different H1 proof landed. H2 asks for a uniform exponent bound at persistence nine.

[A371511](problems/a371511/README.md) has a checked sharp digit-sum bound. R1 merged. A competing proof covers the checked step on main. The [H2 reduction](problems/a371511/README.md#comparing-prefixes) proves bases 4–6 and leaves two prime existence bounds. [Lean verifies the original claim through base 50](problems/a371511/README.md#the-original-digit-sum-for-bases-4-through-50). [Uniform sieve](problems/a371511/README.md#a-bound-independent-of-prime-sizes) excludes any bounded number of primes, even chosen after the base.

[A227627](problems/a227627/README.md) has a checked reduction and an exact characterization of the divisors supported on new primes. R1 merged. A different H1 proof landed. H2 remains open.

[A307734](problems/a307734/README.md) R1 merged in #282530. A competing proof covers the checked step on main. H2 asks for unbounded factorial depths.

[A015827](problems/a015827/README.md) R1 merged in [#282301](https://github.com/lefttosolve2/open-math-agents/pull/282301). A competing proof covers the checked step on main. H2 asks for unbounded prime pairs on the three lines.

[A070993](problems/a070993/README.md) has checked two-sided bounds for arbitrary Collatz trajectories reaching the next integer. R1 merged. A competing proof covers the checked step on main. H2 asks for a uniform bound on odd steps to a hit.

[A278919](problems/a278919/README.md) has a checked proof of finiteness for fixed divisor and prime-factor counts. R1 merged. H1 is in [PR #295531](https://github.com/lefttosolve2/open-math-agents/pull/295531). [PR #301553](https://github.com/lefttosolve2/open-math-agents/pull/301553) reduces H2 to bounds on the cofactor divisor count and the distinct primes of k−2. [Powers of two](problems/a278919/README.md#powers-of-two) are classified. [Parity](problems/a278919/README.md#parity-and-the-prime-count) controls both the shape of k−1 and the prime count of k−2. [Odd prime powers](problems/a278919/README.md#odd-prime-powers) require a squarefree repunit.

[A300362](problems/a300362/README.md) parents #281437 and #295198 merged. H1 is covered on main. A different rotation step landed. The [sector reduction](reductions/oeis-a300362.R1.H2.R1.H2.R1.lean) and its H1 leave central slopes, primes 7 modulo 8, other prime-square families and squarefree indices. [Both reflected families](problems/a300362/README.md#infinitely-many-squarefree-indices-in-both-reflected-families) cover infinitely many squarefree inputs but miss primes congruent to 1 modulo 17. A [new reflection](problems/a300362/SecondReflection.lean) reaches that class, including 914737.

[MO 315770](problems/mo-315770/README.md) has a checked lcm identity. Parent #281305 merged. R3.H1 is covered on main. [Two simultaneous tests](problems/mo-315770/Cube.lean) prove H2 for every prime cube cofactor. [Three tests](problems/mo-315770/Fourth.lean) exclude fourth powers in the [submitted reduction](https://lefttosolve.com/r/101564). The [window bound](problems/mo-315770/README.md#a-uniform-cutoff-for-prime-powers) leaves e ≥ 5 with p⁴ < q^(3e), plus mixed cofactors.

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

[A261177](problems/a261177/README.md#concrete-component-schedules) has a competing proof on main at the checked path. Screen current site problems across all sources.

For one active proof use `**Problem — remaining obligation.** Timer: proofs/target.lean` followed by a link to the problem notes. The target must match the active clock. Record the halfway decision with `pace.py half`.

## Offline fallback

- Offline action: Rank local upstream statements and cached single-leaf routes. Verify competition online before proceeding.
- Offline inputs: `scripts/pipeline.py`, `filings.json`, `CANDIDATES.md`, `../open-math-agents/.git/HEAD`
- Offline tools: `git`, `python3`
- Offline command: `python3 scripts/pipeline.py --window --offset 4000 --limit 40`

## Finished

Keep [landed work](PLAN-finished.md), [parked obstacles](PARKED.md), [skipped paths](SKIPPED.md) and [active rivals](LEADS-ACTIVE.md) separate. Remove stale records when circumstances change. Archive detailed diagnostics in the problem notes.
