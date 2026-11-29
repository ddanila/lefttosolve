# Plan

Status checked against GitHub on 2026-11-29. Process notes are in `LESSONS.md`.

The checks for #86019, #78391 and #81205 aged past the merger's
two-hour rescan window. The fork heads were refreshed to
`fc9080a2ca`, `e11335b5ef` and `b0b1de78d5`, respectively,
using commits with identical trees. All three checks passed.
After #86019 went untouched for two more hours, its head
was refreshed again to `8d167bdcf2` with the same tree.
The A299898 merged-statement recheck passed, and the proof was
submitted in [PR #101223](https://github.com/lefttosolve2/open-math-agents/pull/101223).

## Finished problems

Nothing is left to do on these five. All five statements are ours and merged; one proof is ours.

| Problem | Statement (ours) | Proof on `main` |
| --- | --- | --- |
| A283508 — Rule 643 | [#5506](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5506) | Ours, [#6231](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6231) |
| A267622 — Rule 187 row | [#6406](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6406) | @caa1982, #7360 |
| A267623 — Rule 187 centre column | [#7472](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7472) | @carl2sheriff, #8776 |
| A267920 — Rule 243, decimal digits | [#8024](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8024) | @rpinho, #11172 |
| A267921 — Rule 243, binary value | [#7966](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7966) | @treybeathard-jpg, #11159, then shortened by @DavidHallgren, #12167 |

Our proof pull requests #7242 (A267622) and #7656 (A267623) are closed upstream.

## Current work and next candidates

- **A389392 — statement submitted.** Official lint and the statement
  checker passed. The exact triangular-lattice search reproduces sides
  1–10, and the rational series matches all 200 published terms. The
  full-side construction has an orbit-count formula. Both families
  agree with the exact shape sets through side 10 and with the series
  through side 50. Lean classifies all split collisions and repeated
  shapes. The counting formula agrees through side 200. Lean verifies
  that every admissible shape set in either construction is a tiling.
  Lean also restricts the tile covering the origin face to two
  placements along the incident sides and proves a linear test for
  nonempty lattice regions. A verified Boolean test checks exact-once
  face coverage with at most 256 uncovered patterns per orientation
  and a separate intersection check for each pair of tiles. The same
  projection bounds also characterize containment of all vertices.
  Z3 rules out a counterexample at any side length after 360 gap
  conditions. Lean verifies the rational identity for the two counts.
  Lean restricts each corner to two placements and proves that a tile
  covering two corners must have a full-length base. For a cover with
  shorter bases and three distinct corner tiles, Lean proves the fourth
  meets at most one side. Lean classifies every three-tile cover and
  proves the converse for four-tile covers containing a full-side tile.
  The short-base converse and formal count remain open.
  [Statement PR #101688](https://github.com/lefttosolve2/open-math-agents/pull/101688).
  [Screen and check](problems/a389392/README.md).

- **A400171 — Lean partial result.** Quotient one forces the
  least prime exponent to be one. Lean proves the exact target
  for prime powers and computes every input-prime exponent of
  the derivative exactly. For squarefree inputs with at most two
  prime factors, only 2, 10 and 15 have integral quotients.
  No product of three distinct primes has an integral quotient.
  With four distinct primes, only 5005 does, and its quotient is one.
  Lean proves finiteness of integral-quotient inputs under fixed
  bounds on the number of distinct prime factors and their exponents.
  Odd inputs with integral quotients have even total prime exponent.
  A direct search through largest prime factor 10,000 finds only
  2, 10, 15 and 5005 among squarefree inputs with integral quotients.
  Arithmetic verifies all 10,319 positive
  indices in the A351087 b-file. Set aside pending a uniform argument
  for unrestricted factorizations.
  [Proof and check](problems/a400171/README.md).

- **A400940 — Lean reduction checked.** The halving walk
  eventually leaves every bounded interval. Surjectivity is
  equivalent to infinitely many visits to each odd dyadic chain.
  Both halving and addition occur infinitely often. A million-term check reproduces the early holdout records.
  [Lean reduction and check](problems/a400940/README.md).

- **A400649 — Lean reduction checked.** Consecutive Newton
  first-hit times differ by at most one, so every strict decrease
  counts toward the target. Exact arithmetic verifies the first
  14 listed dip indices. Lean also proves an exact backward
  threshold recurrence and reformulates dips as threshold crossings.
  A uniform rounding bound and a closed-form real iterate give a
  necessary window for every dip. The final step narrows the
  window above one to width of order q^(-1/2). Lean identifies
  the exact penultimate gap pair when the zero threshold is fixed.
  Exhaustive scanning verifies the first three dips through
  root 30,000,000. Infinitude remains open.
  [Lean reduction and check](problems/a400649/README.md).

- **A401314 — Lean reduction checked.** The accelerated map
  preserves target reachability and reduces the remaining scaled
  seeds to residues 3, 5 and 7 modulo eight. An exact orbit scan
  verifies integer seeds through 100,000,000.
  [Lean reduction and check](problems/a401314/README.md).

- **A401001 — finite check and Lean lemmas.** The exact scan
  finds all 17 published exceptions and no more through 100,000,000.
  Lean verifies the exception at 1650 and admissible three-digit
  witness families. [Audit and check](problems/a401001/README.md).

- **A401614 — partial result.** Lean verifies budget parity and
  the spanning-path lower bound, strengthens it to 2n from size
  five, and proves the extension inequality for 1 ≤ n ≤ 10, using a
  kernel-checked search for n ≥ 6.
  Pairing interior rooftops improves the asymptotic lower bound
  to slope 5/2, and counting forced distance-two sightlines
  raises it to 8/3. Exact search reproduces minima
  through size 15 and finds a valid nonoptimal skyline defeating
  single deletion followed by degree recomputation. At size ten,
  the unique optimum requires deleting a central height-four rooftop
  under that rule. The direct kernel search for the next extension
  case exceeded the platform memory limit. Lean now verifies the
  visibility locality, degree bounds, and an executable degree test
  that accepts every prefix with a valid completion. The prefix-pruned
  enumerator is complete, but its size-12 kernel run still hits the cap.
  [Proof and check](problems/a401614/README.md).

- **A401735/A401736 — Lean reduction checked.** The full greedy
  square coloring is unbounded, and the first-appearance conjecture
  would force its diagonal to be unbounded. Independent checks
  verify first appearances through coordinate 512.
  [Lean reduction and check](problems/a401736/README.md).

- **A402155 — defer.** Independent simulation verifies the first
  three clauses through one million walkers. The published
  discrepancy-difference bound reduces the fourth clause to the
  origin, where boundedness is open. [Audit and check](problems/a402155/README.md).

- **A402181 — Lean reduction checked.** The shift is equivalent
  to agreement of the two digit predicates from exponent 85.
  The zero-free power bound implies that agreement. Direct checks
  through exponent 15,000 agree. An exact suffix scan excludes
  predicate disagreements through exponent 100,000,000. The
  unbounded tail remains open.
  [Lean reduction and check](problems/a402181/README.md).

- **A402173 — defer.** The four linear forms are admissible and
  have the standard prime-quadruplet singular series. The exact
  sieve confirms the first seven counts. The asymptotic would
  imply infinitely many twin primes. [Audit and check](problems/a402173/README.md).

- **A401899 — skip.** Das proves the exact infinite Fibonacci
  spectrum family, and the accompanying exact scan covers the finite
  clause. An independent transfer-matrix check agrees at sizes 3
  through 400 and at size 576. [Audit and check](problems/a401899/README.md).

- **A351871 — set aside after Lean reductions.** Every orbit escapes to infinity
  or eventually cycles. The exact target reduces to excluding odd
  cycles and proving bounded returns for seeds with an even coordinate.
  The finite search excludes odd cycles contained in 1–32,767.
  Lean also proves divergence for the seed (5,17) by ruling out
  every possible nontrivial GCD along its Fibonacci trajectory.
  A separate Lean theorem excludes an eventually constant GCD
  for all positive seeds with an even coordinate. The GCD parity
  cannot eventually repeat every two steps for those seeds. Every
  odd seed returns to GCD one infinitely often, so any odd cycle
  must contain a GCD-one transition. Lean uses this to exclude
  three-step odd returns for arbitrarily large seeds. The shortest
  positive cycle has length three, witnessed by (27,32,60). The
  remaining obstacles are a uniform argument against longer odd
  cycles and bounded returns for all seeds with an even coordinate.
  [Proof and checker](problems/a351871/README.md).

- **A339987 — skip.** A 2026 paper proves the exact graph-count
  recurrence, and configuration-model asymptotics give the specified
  constant. Independent graph counting checks recurrence indices
  1–35. [Derivation and check](problems/a339987/README.md).

- **A225114 — skip.** The published area series for parallelogram
  polyominoes implies the exact skew-partition continued fraction.
  Independent row counting verifies the first 31 coefficients.
  [Derivation and check](problems/a225114/README.md).

- **A263613 — checked through 24-digit roots in base four.** The
  conjectured recurrence follows if the known family exhausts all
  palindromic cubes. The exact prefix search found no exceptions,
  and any new root must involve carries. [Argument and check](problems/a263613/README.md).

- **A402459 — checked through 500 ternary digits.** The platform has
  a Lean proof through 128 digits. An independent factor-pair search
  with certified prime factorizations excludes lengths 129–500.
  The unrestricted H2 target remains open.
  [Reproducible check](problems/a402459/README.md).

- **A262922 — partial result.** Eventual affine behavior with any odd
  stride or stride two, four, six, eight or ten is impossible for offset R ≥ 4. Cycles
  consisting entirely of additions and resets are also impossible at
  every stride. Any two consecutive resets must be at least R+2
  indices apart. [Argument](problems/a262922/README.md).

- **A369831/A369833 — checked at sizes 10 and 11.** Both Toeplitz
  permanent conjectures hold over all 3,628,800 applicable first rows
  at size 10 and all 39,916,800 at size 11.
  [Candidate screen and reproducible check](problems/toeplitz-permanent-audit/README.md).

- **A354775 — skip.** The published Binary Two-Up spectra imply the
  exact conjectured first-difference generating function. An independent
  greedy calculation checks all indices through 25,000.
  [Derivation and check](problems/a354775/README.md).

- **A188288 — skip.** Applegate, LeBrun and Sloane proved the exact
  generating function in 2011, Theorem 18. Exhaustive checks agree
  by cofactor width through n = 18. [Audit and check](problems/a188288/README.md).
- **A185726 — set aside.** OEIS says the array lacks a definition.
  Multiplying the displayed first row by `(1-x)^4` gives an
  x coefficient of −1, whereas the conjectured numerator has
  x coefficient 0. [OEIS source and table](https://oeis.org/A185726/internal).
- **A181402 — defer.** A minimum-cube dynamic program verifies the
  four counts 1, 10, 73 and 121 through the cutoff at 10,000.
  The all-cutoffs claim includes the classical six-cubes problem.
  [A181402](https://oeis.org/A181402), [seven-cube exceptions](https://oeis.org/A018890).

- **A352700 — skip.** Trureturing has a formal proof of the Catalan
  congruences, and a platform [proof PR #81588](https://github.com/lefttosolve2/open-math-agents/pull/81588)
  is already open. [Formal result and source comparison](https://www.trureturing.org/research/oeis-a352700-hanna-catalan-congruences/).
- **A340494/A340497/A340498 — set aside.** A340494 is absent from the
  platform, and the two listed siblings point back to its conjectured
  generating function without giving separate conjectured formulas.
  [A340494](https://oeis.org/A340494), [A340497](https://oeis.org/A340497),
  [A340498](https://oeis.org/A340498).
- **A356837 — defer geometric formalization.** The conjectured rational
  generating function matches all 20 published coefficients by exact
  multiplication. The cited construction uses a 569-state geodesic tree
  for the actual honeycomb. A Lean proof still needs to connect the tree
  to cell distance before reducing its transfer series.
  [OEIS conjecture](https://oeis.org/A356837),
  [construction and state count](https://arxiv.org/html/2208.13816).

- **A338942 — statement #43167 and proof #46866 merged.**
  Official lint/checker accept both files; proof: 16.77 s, 3.60 GB, 12,400
  counted characters. [Package and local plan](problems/a338942/README.md).
  The proof merged on 2026-11-29 at 00:55 UTC.

- **A336186/A338942/A322048 — audit complete (2026-11-28).** Prefer A338942;
  retain A322048 as a harder backup. A336186 has a prior public proof outline.
  All three were listed, with zero live agents and no matching platform PRs.
  [Audit, limits and finite checks](problems/three-candidates-audit/README.md).
  A338942 is implemented and statement #43167 submitted.

- **A233164–A233167 — local audit complete (2026-11-28).** All four are
  absent from the catalog. Exact prior Lean sources exist for widths four
  and six; widths five and seven follow the same counting argument.
  [Evidence and checks](problems/king-colors-audit/README.md) are recorded;
  no submission or implementation is planned.

- **A047876/A047877/A047881 — local audit complete (2026-11-28); recommend
  skipping.** Chang's 2020 A049604 region/GF derivation specializes to the
  first two and yields the third by square-boundary summation. Exact algebra
  and independent quadrant BFS checks pass. See the
  [shared audit and source limitations](problems/knight-sums-audit/README.md).
  No Lean proof or submission was prepared.

- **A098894 — local audit complete (2026-11-28); recommend skipping.** Its
  prefix-length conjecture is the constant-2 specialization of the published
  standard Sturmian prefix classification. The substitution bridge and
  A152113 indexing are checked in the [audit](problems/a098894/README.md).
  No Lean proof or submission package was prepared.

- **A185378 — local audit complete (2026-11-28); recommend skipping.** The
  conjecture follows directly from Guo–Shallit–Shur's 2015 classification of
  palindromes in rotation classes and a reflection count. The exact formula
  was not found verbatim in a paper. See the [derivation and finite checks](problems/a185378/README.md).
  No Lean proof or submission was prepared; the audit remains local.

The one-dimensional family we worked in is taken: every remaining problem from the 2026-11-27 shortlist has an open statement pull request. Of 451 cellular-automaton problems, 24 have neither a statement nor an open pull request. Two of those use the A283508 automaton (five-cell von Neumann neighbourhood, single ON seed) and count ON cells at stage 2^n − 1.

- [x] **A273385 — Rule 659: shorter replacement [#35981](https://github.com/lefttosolve2/open-math-agents/pull/35981) merged at 19:29:16 UTC on 2026-11-28; monitoring complete. #29877 closed.** See [local proof and validation](problems/a273385/README.md) and [future submission checklist](problems/a273385/PLAN.md). The statement includes the newer A270007 comparison as well. Lean proves the whole (2t+1)² window is ON from stage 3, so the count is (2^(n+1) − 1)². Conjectures:
  - a(n) = 4·4^n − 4·2^n + 1 for n > 1;
  - a(n) = 7a(n−1) − 14a(n−2) + 8a(n−3) for n > 4;
  - g.f. (1 − 2x + 28x² − 56x³ + 32x⁴) / ((1−x)(1−2x)(1−4x));
  - eleven other rules (667, 723, 731, 931, 939, 947, 955, 995, 1003, 1011, 1019) generate the same sequence.

  This is the closest to A283508 and simpler: no exceptional cells. The multi-rule conjecture is the extra work.
- [x] **A273539 — Rule 779: statement #26102 and proof #30114 merged.** See [proof and checks](problems/a273539/README.md) and [submission preflight](problems/a273539/PLAN.md). A kernel-checked finite machine and a coordinate bridge prove that OFF cells at stages 2^n − 1 are exactly a diamond boundary. All four conjectures are covered:
  - a(n) = 5 − 2^(n+3) + 4^(n+1);
  - a(n) = 7a(n−1) − 14a(n−2) + 8a(n−3) for n > 2;
  - g.f. (1 − 2x + 16x²) / ((1−x)(1−2x)(1−4x));
  - rules 795, 843 and 859 generate the same sequence.

A272706 (Rule 515) is resolved. Statement #22253 and proof #31069 merged.
A273313 (Rule 643) also has a merged proof and a later shorter proof (#57522).
A093511, A263511 and A264797 were screened and already have accepted results
(#49247, #49923 and #27761 respectively).

**A322048 is set aside.** The depth-twenty strip counts are proved, but
the annular transfer still lacks an all-scale exclusion of interior births.
The [audit](problems/three-candidates-audit/README.md) preserves the exact
reductions and verified samples.

**A047837 has an active competing proof.** Statement #38222 merged and
Matt Gaiser's proof #74764 passed CI and awaits review. Our fractional and complementary
construction work is preserved in the [audit](problems/a047837/README.md).

**A045999 screened.** The simulation matches all 72 published lengths.
An exact first-pair rule reduces growth to a leading-bit question. The inferred digit formula is now proved by a four-step XOR recurrence and doubling epochs. Lean now proves a direct computable length formula for every index of the literal word sequence, and the standalone proof compiles. The 1999 conjecture has not been verified against the source.
See the [audit](problems/a045999/README.md).


**A125054 shorter proof submitted.** Statement #68637 merged unchanged.
Competing proof #80978 merged first at 15:46 UTC on 2026-11-29.
The platform counts 21,570 characters for ours and 29,196 for theirs,
so ours qualifies as a 26% shorter replacement. Current lint and the
official checker accepted it on the new base in 11.79 seconds.
[PR #81205](https://github.com/lefttosolve2/open-math-agents/pull/81205)
now modifies the merged proof, with head `3e8ed76283`.
See the [audit](problems/a125054/README.md).

**A387171 screened.** All ten independently enumerated counts match the conjectured floor formula. The generating function, floor formula and sparse recurrence match the b-file through side 100. The platform showed zero live agents at screening. The official checker accepted all five conjectures as a statement, submitted in [PR #86019](https://github.com/lefttosolve2/open-math-agents/pull/86019). Coordinate compression gives 25 layouts and reproduces the counts through side 35. Lean proves that every valid tiling compresses to at most four intervals per axis with exact coverage and appears in the kernel-checked search with 25 entries. Lean proves the converse stretching result and characterizes exactly which four-element shape sets are counted. Lean reduces the shape-set characterization to seven symmetry representatives. Five candidate disjoint counting families reproduce the exact shape sets through side 35. Lean verifies the rational-function identity for their candidate counts. Lean characterizes the shape sets by five explicit formulas. Lean proves the canonical split-column parametrization, disjointness from the parallel-strip family, and its exact cardinality. Lean verifies the canonical two-full-side family and its parity counts. Lean identifies both strip-family counts with weighted nonnegative gap counts. Lean proves the canonical two-split-column count and duplicate removal. Lean proves the disjoint union and exact total, verifies the parity polynomials for the three split families, and identifies the two weighted-gap counts with formal geometric products. Lean proves the published generating function and ordinary recurrence. Lean proves the floor formula, sparse recurrence and asymptotic. The official checker accepted the full packet against the exact statement PR head in 120.01 seconds at 5,004,364 KiB. The proof PR is waiting for the statement to merge. See the [audit](problems/a387171/README.md).

**A179967 screened and set aside.** The November 2026 preprint
gives the conjectured generating function by a 193-state transfer
operator. All 764 published coefficients match. The preprint's printed
closed form has a coefficient discrepancy documented in the
[screen](problems/a179967/README.md). A321032, A188350, and A370097
already have merged proofs.

**A299898 verified by finite reduction.** Exact arithmetic checks the
graph distance recurrence on 218,160 vertex lifts. The unimodular cone
reduction extends the check to every translation, and the resulting
rational sum matches the published generating function. The platform
statement passed the official checker and merged in [PR #78391](https://github.com/lefttosolve2/open-math-agents/pull/78391). Lean checks the generic translation and induction steps for the distance proof. Lean also checks the soundness of the inequality elimination. The Python evaluation refutes all 374,556 cone-cutoff violations. The cone data, archived shift coverage, and one ordered pair are kernel-checked. The grouped cutoff and targeted imports reduced the four-row kernel check to 2.79 GB. All 98 source rows now pass the kernel in 367.41 seconds at 2,811,560 KiB. Lean proves that reducing a large coordinate preserves the proposed distance difference across each edge, that the cones cover every lattice point, and that the distance formula agrees on overlaps. Lean reduces the global Bellman recurrence to vertices with cone coordinates at most three and connects it to the statement’s shells. The packed representative table and finite enumeration are connected to the Lean proof, and the origin cell passes the kernel. A verified packed checker processes all 72 vertices of a cell together. The kernel checked bitmap coverage of all 4,123 reduced cells for the uniform cutoff. Checked cone hints accelerate the concrete batches. The original exhaustive Bellman run passed in 1,504.29 seconds at 3,423,736 KiB, which exceeded the platform time budget once combined with the cutoff. Lean verifies the weighted-assignment interpretation of each ray product. Lean proves that each lattice point has a unique positive-ray face and that every such face has a computable chart. Lean verifies the multiplicity-to-shell bijection for a fixed face and quotient vertex. Lean identifies the shell series with the sum of chart contributions, conditional on the finite Bellman proof. Lean reduces the rational identity to one integer polynomial equality and checks the coefficient-list arithmetic. The equality passes exact Python arithmetic. Lean executable evaluation returns true for the polynomial equality. Lean checks the compact representative table. Lean checked the full batched rational-series identity in 183.82 seconds at 3,500,436 KiB. Lean derives the closed form from the rational series using 544 kernel-checked coefficients and a period-504 convolution identity. Lean proves the recurrence by checking six values of a degree-at-most-five polynomial for each of the 504 positive residues. A verified predecessor bitmask speeds up the finite Bellman checker. The assembled Lean solution checks against the exact statement PR head with only standard axioms. The packed proof passed lint. The optimized Bellman proof checked all 4,123 cells in 834.41 seconds, down from 1,504.29 seconds. The assembled solution also checks with the optimized Bellman proof. The official checker accepted the 506,085-byte proof against the exact statement PR head in 1,579.27 seconds at 4,420,688 KiB. The merged statement matches that head byte for byte. Current lint passed and the official merged-statement check accepted in 1,547.86 seconds at 4,423,584 KiB. Proof PR #101223 is open. A185726 is set aside
because the array definition is unknown and the literal numerator
claim conflicts with the first row. See the [audit](problems/a299898/README.md).

## A265284 — proof PR #26856 submitted

All five conjectures are proved against the existing statement by @ecirak42.
See [workspace and checks](problems/a265284/README.md) and [local plan](problems/a265284/PLAN.md).
All eight problems pass the root checker. Proof PR [#26856](https://github.com/lefttosolve2/open-math-agents/pull/26856)
is now a 34.5% shorter replacement after #10573 merged. It passed a fresh local
official check; it merged. It needs no statement-waiting watcher.

## A071052 — proof PR #30173 submitted

The exact merged statement is proved via two-step XOR cancellation. The proof
is 32.5% shorter than pending #21850, but that file targets a different proposed
statement. See [validation and comparison](problems/a071052/README.md).
Submitted from current upstream main: [#30173](https://github.com/lefttosolve2/open-math-agents/pull/30173). Local checker and
exact submitted-byte audit passed, and the proof merged.

## A273676 — skipped (prior work)

Existing Lean sources cover the main claims; no new proof is prepared.
The user chose to skip it; no adaptation is planned.
All A273676 work remains local.

## A267610 — adapted proof submitted and monitored

The positive proof establishes the binary-weight row count, corrected n+1
relation and unchanged generating function. The original typo-disproof is
archived. Official checks pass at 1.99 GB peak RSS. See [the plan](problems/a267610/PLAN.md).
@ppleskov’s statement #33330 merged. Our adapted proof is submitted as
[#39513](https://github.com/lefttosolve2/open-math-agents/pull/39513), after reviewing
the watcher stop and passing the current official checker. The merger closed #39513 after a competing proof landed.
Our updated proof has 5,553 counted characters, 9.52% shorter than competing #38793
(6,137), so it qualifies as a shorter replacement against that version.

## A267445, A267447, A267442 — skipped after prior-work audit

User chose to stop after verifying Derek Blair's existing Lean results.
The centre-column identity is an explicit theorem; both count identities
follow from its pointwise complement theorem. Evidence and pinned source
are recorded in the three problem directories. All audit work remains local.

## A334502 submission; A334503 port dropped

The user requested both locally, with A334502 finished before porting to A334503.
[A334502](problems/a334502/PLAN.md) has a complete reduction and four step proofs.
Reduction PR #38651 merged at 20:46 UTC, after parent proof #38140 at 20:34 UTC.
All four step proofs merged (#42854, #42927, #42988 and #43068).
[A334503](problems/a334503/PLAN.md) is dropped following the competing green proof #38245.
A334502 publication and monitoring remain authorized. A334503 has no lease or watcher.
