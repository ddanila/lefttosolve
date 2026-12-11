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
| Erdős 982 R1.H2.R1.H2 | Exclude the generated configuration for convex polygons with `2m` vertices, `m ≥ 7`. | At 16:56 UTC the exact proof path was free on upstream main, parent blob `1bbd8cd6c8` was present, and no receipt was pending. The two open search hits #110235 and #227561 lack this path. The sibling reduction R1.H2.R2 gives a real-coordinate route via a diameter and the bipartite graph of radius labels on one side. H1 bounds the edge count strictly below the number of labels, while H2 asks for a candidate with at least as many edges as labels. At this check both sibling proof paths were absent on main and had no pending receipt. The [rational-coordinate theorem](https://hexagonmath.org/pdf/2612.00264v1#page=1) gives a separate result, but perturbing a real configuration to rational coordinates can split equal distances and invalidate the counterexample hypotheses. For H1, a cycle gives a concrete contradiction: take its least squared radius at the first endpoint and the lesser of the two neighboring radii at the second endpoint. With the diameter normalized to (0,0) and (1,0), a point with squared radii u,v has x=(1+u-v)/2 and height squared u-x². The two cycle neighbors bracket its x-coordinate and are both higher, since increasing u or v strictly increases height squared inside the diameter lens. The chosen vertex lies between their chord and the base segment, contradicting strict convexity. Live recheck at 17:01 UTC found three earlier exact H1 PRs (#207159, #227561 and #247797). The check on #247797 passed at head `5c005cadcc`. H2 remains the useful target. For a candidate with at most m−1 labels per diameter endpoint, removing the shared diameter length leaves at most 2m−4 endpoint-tagged labels globally. A diameter with all 2m−2 remaining vertices on one side would already contradict H1. With both sides nonempty, H1 forces the sum of their incident-label counts to be at least 2m, so at least four endpoint-tagged radius labels must occur on both sides. More precisely, if the two side forests have c₊ and c₋ components, their combined incident-label count is 2m−2+c₊+c₋, so the overlap is at least 2+c₊+c₋. Convexity and the diameter choice alone allow large overlap: a regular 2m-gon with opposite endpoints repeats all m−1 non-diameter labels at each endpoint across the two sides. The regular example has m distances per vertex, so the comparison table’s tighter bound is essential. The separate root reduction R2 uses two-vertex deletion and the case of one triple shell with every other shell doubled. Both of its proof paths were absent in the live tree during this review. |




## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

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
