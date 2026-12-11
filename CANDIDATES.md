# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## Leads to screen

Each lead needs the six screens before it can move up. For a scheduled follow-up, write “Next check at YYYY-MM-DD HH:MM UTC.” Add “Next check via GitHub.” if an API read is required.

| Problem | Claim | Known so far |
| --- | --- | --- |
| Erdős 982 R1.H2.R2.H2 | Find a diameter side whose vertex count is at least its count of endpoint-tagged radius labels. | At upstream `76c9b96061`, [the diameter-side forest lemma](https://github.com/lefttosolve2/open-math-agents/pull/247797) is present, and both R2.H2 and R1.H2.R1.H2 proofs are absent with clear exact receipt queues. A candidate has both sides nonempty, since a single side would have 2m−2 edges and at most 2m−2 labels, contrary to the forest lemma. If the two side forests have c₊ and c₋ components, their combined incident-label counts sum to 2m−2+c₊+c₋. The union has at most 2m−2−s labels, where s counts diameter endpoints whose only vertex at diameter distance is the other endpoint. At least c₊+c₋+s tagged labels therefore occur on both sides. The earlier lower bound of four requires s=2 or additional components. The regular example allows many shared labels and has m distances per vertex, so the comparison table’s tighter bound remains essential. |
| A247790 R1.H1.R1.H2 | Classify the square prime-power repunit in the even-exponent branch. | Parent landed in `44d1acef518`. The exact proof and receipt were absent at 23:22 UTC. H1 has [exact PR #260523](https://github.com/lefttosolve2/open-math-agents/pull/260523), blob `085a7ffc4e`. For H2, the landed A208242 R1.H4.R1.H1 proof contains `A208242.H4Square.ljunggren_square`, which returns the bases, lengths and square roots. The length here is a+1, an odd integer greater than two. Applying the lemma with square root r^(e/2) gives t=3, a=4 and r^(e/2)=11. Primality of 11 then gives r=11 and e=2. Reuse the checked Ljunggren proof with credit and validate against the exact target wrapper. The wiki claim timed out at 23:22 UTC. Next check at 2026-12-11 23:38 UTC. |

## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

- 2026-12-11, A400506 R1.H2. Pinned upstream `44d1acef518` has the squeeze-lemma parent at `3ed8d1d5e2`. The exact receipt queue is clear, and [PR #260389](https://github.com/lefttosolve2/open-math-agents/pull/260389) already adds the exact proof at `76e02cfa81`.
- 2026-12-11, wiki reuse screening at `44d1acef518`. Erdős 101 item 848118 changes a positive incidence hypothesis in the landed sibling to its negation. Erdős 1052 items 856853 and 857392 change the valuation hypotheses, respectively replacing equality modulo 802 by inequality and replacing residue 8 modulo 48 by residue 40. Items 858540 and 858801 change several hypotheses, including valuation parity, and 858801 also changes the conclusion. The proof for 857392 ignores the changed hypothesis and was successfully adapted and filed as receipt #84180. The other four are not direct reuses. Items 856854 and 857919 already have exact pending receipts #76935 and #76983.

- 2026-12-11, A275345 R2.H1. Pinned upstream `636270e9a8` contains [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/240350) at `439c4ba4e1`. The remaining one-prime extension has no exact proof or pending receipt. Using the landed reciprocal-radius equation, a strict balancing move from exponents a,b with a≥b+2 to a−1,b+1 strictly increases the coefficient product for every integer r>1. Indeed the consecutive ratios of binomial(r+e−1,e) are (r+e)/(e+1), decreasing in e. At an equal reciprocal radius, both positive series would have to equal the same value, so signatures related by strict majorization cannot have equal radii. Pointwise comparison alone cannot handle every pair: (6,1,1) and (4,4) give coefficient products 28 and 25 at r=2, then 500500 and 511225 at r=10. The full one-prime extension remains open. [OEIS A275345](https://oeis.org/A275345)

- 2026-12-11, A398603 R1.H2.R2.H2. The exact proof queue was clear. The wiki claim timed out, so there is no verified lease. For an inert prime r with 2r ≤ n, the first 2r terms cover every residue twice if r does not divide d. The two multiples of r have difference rd, so at most one is divisible by r², contradicting the landed inert-prime square divisibility lemma. Thus every such r divides d, and normalization excludes these primes from the distinguished square root t. At n=38 the required divisor of d is already 4·3·7·11·19 = 17,556. More generally, if m−di=t² and r divides t, both i<r and n−1−i<r are necessary, by testing the term r places away in either direction. These conditions do not yet produce the required progression without zero coordinates.

- 2026-12-11, A160324 conjecture2 R1.H1.R1.H1.R1.H3. Upstream `636270e9a8` has parent `e02c3ea2f1`, with no exact proof or pending receipt. An exact integer screen found no violation of the factor-16 count comparison for 1,000 through 3,000. A proof preserving the square coordinate fails: at n=1,027 and w=32, the unrestricted pairs (7,3) and (1,5) contribute, while the nonnegative pentagonal and hexagonal values at most 3 are both {0, 1}, whose pairwise sums omit 3. The uniform comparison needs a route that can change the square coordinate. [OEIS A160324](https://oeis.org/A160324)
- 2026-12-11, A066023 R2.H2. Upstream `636270e9a8` has parent `2954c5d8d4`. The exact queue is clear and [PR #259737](https://github.com/lefttosolve2/open-math-agents/pull/259737) has an active reduction for this target. Released the wiki claim.

- 2026-12-11, MO 206188 R2.H2. Upstream `636270e9a8` contains the parent at `dfed71ebd5`. The exact proof and receipt queue were clear, but [PR #259668](https://github.com/lefttosolve2/open-math-agents/pull/259668) adds a competing reduction at `986b7e9475`. Its chief-factor split isolates the nonabelian obstruction. Released the wiki claim.

- 2026-12-11, PrimorialPrime composite Euclid R1.H2. Upstream main at `76c9b96061` has the exact proof at blob `a465cec9b5`. It applies the prime divisor dichotomy to the supplied proper divisor.
- 2026-12-11, A370500 R1.H2. The exact finite fixed-point claim has pending site receipt #18376.

- 2026-12-11, A202274 R1.H2. Stopped after commit `540191c7` checked the exclusion of power-of-two binary indices through 2^37. The proof gives a finite lower bound for indices divisible by 32. The remaining indices require a further argument.
- 2026-12-11, A256224 R1.H1. The exact finite coverage proof has pending site receipt #37258. Released the wiki claim.
- 2026-12-11, A228947 R2.H2. The exact three-prime support proof has pending site receipt #81104. The wiki returned `already_submitted`.

- 2026-12-10 17:09 UTC, A000225 R2.H3. The exact desk returned `proof_pending` although the public receipt search had been clear. Native main `50d1b141f3` had parent `d70fd714b3`, statement `3b78418a26` and no proof. Wiki reuse 1337228 declares H2, but the Fermat divisor argument matches H3. An independent integer check verified 43,428 proper divisors for `3 ≤ n ≤ 8`. Native upstream `ddd8b8bc0d` later verified that a proof landed at blob `bc6fdd5472`.
- 2026-12-10, A367742 R1.H1. Native upstream commit `3396459653` confirmed parent blob `d25d597b8a` and an absent proof path. The exact site queue was clear. Wiki adaptation 1346426 is a 598-byte wrapper around the parent’s digit construction. GitHub search returned open exact-title PR #244999 and batch #246698. The Contents route returned HTTP 429 with request ID `8642:18E3CD:3A1CE6D:5766360:6B1ADC5C` and 4,933 primary requests remaining. At 17:09 UTC the exact desk returned `proof_pending`. At 17:22 UTC GitHub confirmed that both PRs contain the exact file. #244999 passed at head `274da7933f`, while #246698 had a skipped check. Leave the slot to the earlier checked proof.
- 2026-12-10, proposition comparison for Erdős 107 wiki reuse 1384653. The parent at pinned upstream main gives H1 the clause `h 3 4 6 = true` and H2 its negation. The copied decision-list proof targets H1. The H2 branch requires its own certificate.
- 2026-12-10, wiki reuse offsets 150–350. Adaptation 1384652 has the advertised Erdős 107 target and no pending receipt, but open batch #248425 contains its exact proof path. Ramsey adaptation 1327607 likewise has an exact competing PR #245506. Adaptations 1384653, 1319749, 1025066 and 1346040 declare sibling targets, so they need proposition comparison before checker work.
- 2026-12-10, ready-frontier recheck. A238267 R1.H1 appeared free in the local upstream snapshot, but the live tree already has proof blob `6645fd351e`. Four other adaptations with matching declaration names had earlier receipts: A357992 #75360, MO 374016 #69292, A256224 #37258 and A357377 #76843. A217494 R1.H1 still has exact-path PR #157328 open.
- 2026-12-10, Erdős 1052 wiki reuse screening. 915411 already has open exact PR #100968. The desk returned `not_found_or_solved` for 915950 even though its exact proof path was free on main. Adaptation 917157 declares the sibling H2 instead of H3, and 917418 declares the sibling H2 instead of H1. Those two adaptations require a separate proof review before any checker run or filing.
- 2026-12-10, Erdős 101 `R3.H2.R1.H2.R3.H2.R1.H3.R1.H3.R2.H2` (wiki reuse 906463). The exact proof path was free and the parent reduction was present. Skip this reuse: the donor proves the shared-anchor case, while the target assumes no shared anchor. The desk also records a failed checker run for the adaptation.

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
