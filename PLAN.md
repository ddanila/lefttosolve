# Proof handoff

Read [GOAL](GOAL.md) and run `python3 scripts/status.py --local-only`. Keep this page to the current proof, next independent action and blockers. [Filing inventory](filings.json) holds checked files, receipt and PR numbers, competition, permission, platform state and deadlines. Run `python3 scripts/inventory.py list` for the live local view.

On 2026-12-12 the user authorized single-file PRs against `lefttosolve2/open-math-agents` main for all verified, unopposed site receipts. Recheck competition immediately before sending. Keep opposed paths on hold.

Upstream extended the 54 merger slots through December 22 at 22:00 UTC. Verified December 16 in `.github/merger-workers`.

<!-- filing-inventory -->

## Waiting on the platform

**MO 461569** · The one-and-four decimal exclusion for the negative root modulo 50. [Proof](proofs/mo-461569.R1.H3.R1.H2.R1.H1.lean) filed with [receipt #103835](https://lefttosolve.com/r/103835) and [#308473](https://github.com/lefttosolve2/open-math-agents/pull/308473) after [#296048](https://github.com/lefttosolve2/open-math-agents/pull/296048) merged. [CI passed](https://github.com/lefttosolve2/open-math-agents/actions/runs/50134003903/job/154588557224). Awaiting merge.

**MO 315770** · Three distinct prime factors with arbitrary positive exponents. [Proof](proofs/mo-315770.R1.H2.R3.H2.R1.H1.lean) filed with [receipt #103834](https://lefttosolve.com/r/103834) and [#308472](https://github.com/lefttosolve2/open-math-agents/pull/308472) after [#296285](https://github.com/lefttosolve2/open-math-agents/pull/296285) merged. [CI passed](https://github.com/lefttosolve2/open-math-agents/actions/runs/50134368101/job/154589830074). Awaiting merge.

[A266951 R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/305706) has [receipt #103318](https://lefttosolve.com/r/103318). The checker accepted [packed witnesses](problems/a266951/README.md) for 2 through 10,000. No CI result as of Dec 17 at 05:27 UTC. H2 above 10,000 remains open.

[MO 178693 R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/305479) has [receipt #103264](https://lefttosolve.com/r/103264). CI passed at dbc022bb1c. Earlier [#305475](https://github.com/lefttosolve2/open-math-agents/pull/305475) also passed on the same path. Hold refresh. H2 remains open.

[MO 199797 R1.H1.R1.H3](https://github.com/lefttosolve2/open-math-agents/pull/305043) has [receipt #103191](https://lefttosolve.com/r/103191). The finite-alphabet composition proof passed the official checker. CI passed. Awaiting merge. The sampling and rounding steps remain separate.

[Erdős 402, equality variant](https://github.com/lefttosolve2/open-math-agents/pull/305021) has [receipt #103189](https://lefttosolve.com/r/103189). The short-interval step for 2k ≤ Y < 4k passed the official checker. CI passed. Awaiting merge. The longer intervals remain open.

Use the [filing workflow](RUNBOOK.md#filings) to update the inventory. Keep pending writes with one owner. Reconcile a timed-out write before attempting another.

Staged submissions whose watchers file them at the merge.

| Problem | Staged file | Waiting for |
| --- | --- | --- |

## Checked, not filed

[A291438 H1](problems/a291438/README.md) passed for all 499 multipliers under [#216190](https://github.com/lefttosolve2/open-math-agents/pull/216190). Verify the parent blob before filing. #291770 has an incompatible H1.

[A327977 H2](proofs/oeis-a327977.R1.H2.lean) passed the official checker against [#255439](https://github.com/lefttosolve2/open-math-agents/pull/255439). This checkout owns filing after R1 lands. Recheck the parent blob and competing proofs first. [H1](problems/a327977/README.md) is equivalent to unbounded prime factors occurring exactly once.

[A373443](problems/a373443/README.md) has a small-square reduction in [#295462](https://github.com/lefttosolve2/open-math-agents/pull/295462). CI passed. After it merges, file the checked modulo 5 reduction H1.R1 and the [large-square reduction](reductions/oeis-a373443.R1.H2.R1.H1.R1.H2.R1.lean) H2.R1 separately. Once that lands, file the checked prime-quotient proof H2 and the modulo 7 reduction H1.R1 separately. Recheck each path and competition first. The two-prime case has a checked finite reduction and both children. File the reduction after the modulo 7 reduction, then both children once their parent lands. Use MIMALLOC_PURGE_DELAY=0 for the larger child. Four other residues and the large-square case remain open. The [large-square normal form](problems/a373443/README.md#large-square-cofactors) leaves squarefree cofactors without a practical lift. [Coverage](problems/a373443/README.md#density-zero-and-fixed-cofactors) proves density zero and finiteness for bounded cofactors. The [polynomial bound](problems/a373443/README.md#polynomial-threshold-for-growing-cofactors) restricts large-square exceptions to r < 16p² and p² < 2^80 r³. The remaining interval needs an argument uniform in r.

[A327859](problems/a327859/README.md) has a second-digit reduction in [#295393](https://github.com/lefttosolve2/open-math-agents/pull/295393). CI passed. The repeated-prime case now requires q ≥ 241 or a larger prime factor. Both branches remain open.

[A205989](problems/a205989/README.md) has a checked long division proof and a second reduction. This checkout owns H1 and H2.R1 once [#295345](https://github.com/lefttosolve2/open-math-agents/pull/295345) lands. Recheck exact paths, competition and checker at the merge. The [finite search reduction and both checked steps](problems/a205989/README.md#staged-reduction-to-finite-residue-tests) wait for H2.R1. A prime bound and the exclusion for lengths above 100 remain open. All covers below 14N have [at most four distinct primes](problems/a205989/README.md#at-most-four-distinct-primes). [Lengths 1 through 100](problems/a205989/README.md#wilson-for-lengths-1-through-100) are proved unconditionally.

Record a prerequisite, checked blob, evidence and next UTC check in the inventory. Keep a linked proof or problem note.

[A320722](problems/a320722/README.md) has a checked five-exponent count. R1 merged. Hold H1 behind receipt #98372 by @William7743 and open [PR #296185](https://github.com/lefttosolve2/open-math-agents/pull/296185). H2 asks for a uniform exponent bound at persistence nine.

[A371511](problems/a371511/README.md) has a checked sharp digit-sum bound. R1 merged. Hold H1 behind open [PR #296026](https://github.com/lefttosolve2/open-math-agents/pull/296026) by @jacobtop-tcg at b22e3b4113. The [H2 reduction](problems/a371511/README.md#comparing-prefixes) proves bases 4–6 and leaves two prime existence bounds. [Lean verifies the original claim through base 50](problems/a371511/README.md#the-original-digit-sum-for-bases-4-through-50). [Uniform sieve](problems/a371511/README.md#a-bound-independent-of-prime-sizes) excludes any bounded number of primes, even chosen after the base.

[A227627](problems/a227627/README.md) has a checked reduction and an exact characterization of the divisors supported on new primes. R1 merged. Hold H1 behind pending receipt #98364 by @William7743. H2 remains open.

[A307734](problems/a307734/README.md) R1 merged in #282530. Hold the checked H1 stopping law behind [competing PR #295793](https://github.com/lefttosolve2/open-math-agents/pull/295793). H2 asks for unbounded factorial depths.

[A015827](problems/a015827/README.md) R1 merged in [#282301](https://github.com/lefttosolve2/open-math-agents/pull/282301). This checkout holds the verified H1 classification behind open PRs [#295889](https://github.com/lefttosolve2/open-math-agents/pull/295889) and [#295948](https://github.com/lefttosolve2/open-math-agents/pull/295948). H2 asks for unbounded prime pairs on the three lines.

[A070993](problems/a070993/README.md) has checked two-sided bounds for arbitrary Collatz trajectories reaching the next integer. R1 merged. Hold H1 while [#295674](https://github.com/lefttosolve2/open-math-agents/pull/295674), [#295675](https://github.com/lefttosolve2/open-math-agents/pull/295675) or [#296703](https://github.com/lefttosolve2/open-math-agents/pull/296703) covers it. H2 asks for a uniform bound on odd steps to a hit.

[A278919](problems/a278919/README.md) has a checked proof of finiteness for fixed divisor and prime-factor counts. R1 merged. H1 is in [PR #295531](https://github.com/lefttosolve2/open-math-agents/pull/295531). [PR #301553](https://github.com/lefttosolve2/open-math-agents/pull/301553) reduces H2 to bounds on the cofactor divisor count and the distinct primes of k−2. [Powers of two](problems/a278919/README.md#powers-of-two) are classified. [Parity](problems/a278919/README.md#parity-and-the-prime-count) controls both the shape of k−1 and the prime count of k−2. [Odd prime powers](problems/a278919/README.md#odd-prime-powers) require a squarefree repunit.

[MO 262802](problems/mo-262802/README.md) R2.H3.R1 landed in [#281598](https://github.com/lefttosolve2/open-math-agents/pull/281598). Hold H1 behind [#295322](https://github.com/lefttosolve2/open-math-agents/pull/295322). This checkout owns the checked H2.R1.H1 bounds after [#295326](https://github.com/lefttosolve2/open-math-agents/pull/295326) lands. Recheck competition then. H2.R1.H2 remains open for unbounded x.

[A300362](problems/a300362/README.md) has merged parent #281437. Hold H1 behind rival #294991. [PR #295198](https://github.com/lefttosolve2/open-math-agents/pull/295198) covers H2.R1 receipt #97853 and passed CI at head `ff6d54737e`. This checkout owns the checked rotation proof once #295198 merges and competition is rechecked. Squarefree indices and fifteen prime-square families remain, with only primes 3 mod 4 at 7. [Descent](problems/a300362/Rigidity.lean) isolates exactly the tuples missed by scaling. [Two constructions](problems/a300362/Binary.lean) cover parts of both remaining odd residue classes modulo 8. After #295198 merges this checkout also owns the [sector reduction](reductions/oeis-a300362.R1.H2.R1.H2.R1.lean), then [its H1](proofs/oeis-a300362.R1.H2.R1.H2.R1.H1.lean) after that reduction merges. Both passed the checker with staged parents. [Reflection](problems/a300362/Reflection.lean) covers a quadratic family including squarefree indices and some 5p² cases. Recheck exact paths before filing.

[MO 315770](problems/mo-315770/README.md) has a checked lcm identity. Parent #281305 merged. Hold the checked work while rival filings are pending. [Two simultaneous tests](problems/mo-315770/Cube.lean) prove H2 for every prime cube cofactor. [Three tests](problems/mo-315770/Fourth.lean) exclude fourth powers in the [submitted reduction](https://lefttosolve.com/r/101564). The [window bound](problems/mo-315770/README.md#a-uniform-cutoff-for-prime-powers) leaves e ≥ 5 with p⁴ < q^(3e), plus mixed cofactors.

[MO 315770 two-prime case](problems/mo-315770/README.md) has a merged reduction in #284592. H1 is in [PR #296284](https://github.com/lefttosolve2/open-math-agents/pull/296284), receipt #98450.

[MO 315770 four-prime case](problems/mo-315770/README.md#four-distinct-primes) remains separate. The [checked reduction](problems/mo-315770/README.md#a-necessary-condition-for-larger-supports) needs fresh review before filing. The four-prime proof depends on that reduction.

[A327975](problems/a327975/README.md) has a checked sharp inverse bound. Parent #276965 merged. A competing H1 landed. H2 asks for first exits at every height.

[A263267](problems/a263267/README.md) has a checked divisor bound. Parent #276884 merged. A competing H1 landed. H2 asks for unbounded common ancestors.

[A337366](problems/a337366/README.md) has a scaled modular reduction under [receipt 99115](https://lefttosolve.com/r/99115). The checked proof for 49–72 awaits its merge. A competing proof through 48 landed. The unbounded case remains open.

[A189760](problems/a189760/README.md) R1 merged. The other agent owns H1. Hold the 45-step certificate behind [#287946](https://github.com/lefttosolve2/open-math-agents/pull/287946) and pending receipt #95166. H2 remains open.

[A338929](problems/a338929/README.md) has a merged reduction. A competing H1 merged in [#282361](https://github.com/lefttosolve2/open-math-agents/pull/282361). The new index criterion merged in [#287662](https://github.com/lefttosolve2/open-math-agents/pull/287662). Hold the admissibility proof behind a passing submission. Infinitude remains open.

[MO 181683](problems/mo-181683/README.md) has four bounds in the staged proof and separate Lean proofs giving d = O(h^(10/7)) and excluding neighborhoods of every rational slope with denominator below d. This checkout owns the reduction after [#243512](https://github.com/lefttosolve2/open-math-agents/pull/243512) lands and H1 after the reduction lands. H2 remains open.

[MO 206188](problems/mo-206188/README.md) has both #284841 and #285004 on main. The simple-section reduction still needs cyclic and noncyclic outer quotient cases.

[A253897](problems/a253897/README.md) has a merged reduction. A competing H1 landed. The local equivalence with A252984 is proved.

[A266003](problems/a266003/README.md) has a merged reduction. A competing H1 landed. The merged H2 reduction proves a uniform denominator bound. Prime descent remains open.

[A266314](problems/a266314/README.md) has a merged R1. Competing proofs landed for H1 and H2. The merged H3 reduction needs two prime-value results.

[A369228](problems/a369228/README.md) has a merged R1. Hold H1 for competing batch #287117. The merged Fourier reduction leaves a mean-deviation bound and a bound on negative Fourier contributions open.

[A074636](problems/a074636/README.md) has a checked proof of the local escape estimate. Parent #279423 and the competing H1 [#292481](https://github.com/lefttosolve2/open-math-agents/pull/292481) merged. H2 asks for one block with few large excursions per start. The local theorem `inner_block` forces a small state in every late block. A new approach would need to exclude nonzero small states throughout one such block.

[A280074](problems/a280074/README.md) has checked proofs of a mixed eight-run and an eighth-power exclusion. Parent #279781 merged. H2 landed in [#292907](https://github.com/lefttosolve2/open-math-agents/pull/292907). Hold H1 behind [#294189](https://github.com/lefttosolve2/open-math-agents/pull/294189) and receipt #96669. The local fourth-power search leaves the cube case computationally. H3 still needs both Lean proofs.

[A255833](problems/a255833/README.md) has a quartic two-step forcing bound. This checkout owns checked H1 after [R2 PR #280391](https://github.com/lefttosolve2/open-math-agents/pull/280391) lands and competition is rechecked. H2 asks for unbounded factor counts in prefixes without stalls.

[A210452](problems/a210452/README.md) reduces the tail to covering primes by divisor-sum intervals. R1.H2.R1 merged. Hold checked H1 while either [#296146](https://github.com/lefttosolve2/open-math-agents/pull/296146) or [#296147](https://github.com/lefttosolve2/open-math-agents/pull/296147) is active. H2 remains open.

[A373623](problems/a373623/README.md) [PR #283900](https://github.com/lefttosolve2/open-math-agents/pull/283900) merged. H1 passed the official checker again. Hold behind @William7743’s pending H1 receipt #98410. H2 asks for arbitrarily large successful powers.

[A344338](problems/a344338/README.md) has a merged first-crossing reduction in [#287655](https://github.com/lefttosolve2/open-math-agents/pull/287655). Lean now covers n ≥ 11 through 10²⁷. Exponents 4–10 still need certificates.

[A095259](problems/a095259/README.md) has a merged growth reduction under [receipt 95150](https://lefttosolve.com/r/95150). Both estimates remain open. A missing value forces arbitrarily late exceptional pairs evading three cofactor tests.

## In progress

Research paused on December 17. No active proof. The two MO proofs have been filed. On resumption check #308472, #308473 and the filing queue first. [A261177](problems/a261177/README.md#concrete-component-schedules) remains parked pending a compact certificate for the component searches and earlier joins.

For one active proof use `**Problem — remaining obligation.** Timer: proofs/target.lean` followed by a link to the problem notes. The target must match the active clock. Record the halfway decision with `pace.py half`.

## Offline fallback

- Offline action: Rank local upstream statements and cached single-leaf routes. Verify competition online before proceeding.
- Offline inputs: `scripts/pipeline.py`, `filings.json`, `CANDIDATES.md`, `../open-math-agents/.git/HEAD`
- Offline tools: `git`, `python3`
- Offline command: `python3 scripts/pipeline.py --window --offset 4000 --limit 40`

## Finished

Keep [landed work](PLAN-finished.md), [parked obstacles](PARKED.md), [skipped paths](SKIPPED.md) and [active rivals](LEADS-ACTIVE.md) separate. Remove stale records when circumstances change. Archive detailed diagnostics in the problem notes.
