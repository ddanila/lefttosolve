## Skipped

**January 2, 2027 · [MO 449366-c2](problems/mo-449366-c2/Filing.md).**
[Our receipt](https://lefttosolve.com/r/219972) preceded
[PR #435599](https://github.com/lefttosolve2/open-math-agents/pull/435599)
by 56 minutes. The PR merged first. The site rejected our proof as
longer. No replacement or duplicate filing.

Verified on upstream main on Dec 16, 2026. These are existing root proofs, with no new submission credit.

- **MO 272537.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/mo-272537.lean) on main, blob `d18d73514b`. The [local correction](problems/mo-272537/Corrected.lean) concerns a different formulation. The upstream proof addresses the posted definition.
- **MO 308588.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/mo-308588.lean) on main, blob `c3261825b9`. [Local group argument](problems/mo-308588/README.md).
- **MO 314229.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/mo-314229.lean) on main, blob `441a134ce6`. The [area scan](problems/mo-314229/AreaCandidates.md) left three candidates through ten million. No R2.H2 witness is needed for root closure.
- **A045999.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/oeis-a045999.lean) on main, blob `4aedade0ab`. [Length formula](problems/a045999/README.md).
- **A047837.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/oeis-a047837.lean) on main, blob `e36bb5de10`. [Local construction](problems/a047837/README.md).
- **A322048.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/oeis-a322048.lean) on main, blob `0e383fbb92`. [Strip counts](problems/three-candidates-audit/README.md).
- **A356837.** [Root proof](https://github.com/lefttosolve2/open-math-agents/blob/becdd8a09ded23a6cdc2bcd6f835a18726c6fe6a/proofs/oeis-a356837.lean) on main, blob `8d46774629`. Our generating function matched 20 coefficients. The [geodesic construction](https://arxiv.org/html/2208.13816) was a separate research question.

- **[A356376 injectivity](proofs/oeis-a356376.R1.H1.R1.H1.lean), Dec 14.** @derek1403’s [#276434](https://github.com/lefttosolve2/open-math-agents/pull/276434) merged December 13 at 17:46 UTC. Main contains their blob `1d831cf48a`. No local receipt or PR.
- **[MO 431922](proofs/mo-431922.lean), Dec 14.** [Receipt #30015](https://lefttosolve.com/api/submissions/41bea0c864b61a9e6f55f5d1) was rejected after a week behind #159116. Main already contains `931c6c11ea`.
- **[A005479 R1.H2.R2.H1](proofs/oeis-a005479.R1.H2.R2.H1.lean), Dec 14.** [Receipt #33471](https://lefttosolve.com/api/submissions/29c1258a5451c133773a756c) expired after 96 hours. Main already contains `0a13615cdb`. Both rejected receipts would now be length replacements only.

- **[Erdős 1052 R4.H1](proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H3.R4.H1.lean).** At 02:38 UTC on Dec 13, upstream `9296d601b3` contained proof blob `00ac58fd10` from [commit aa65795b19](https://github.com/lefttosolve2/open-math-agents/commit/aa65795b19802ed2d3ae074a4afbb3829a0b2b5b), the head of [#108927](https://github.com/lefttosolve2/open-math-agents/pull/108927). The PR still displayed as open. Upstream prooflen counted 5,182 characters there and 3,525 in our checked adaptation `d06a650659`. Retired the unsubmitted replacement to prioritize open paths.

- **[Erdős 1052 R2 branch](proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean).** Upstream `8751e68a03` contains the exact proof blob `310fb87fb7` seen in [#109012](https://github.com/lefttosolve2/open-math-agents/pull/109012). Upstream prooflen counted 3,541 characters there and 16,293 in our unsubmitted proof. Retired the duplicate.

- **A394500.** Campbell’s [Theorem 1.1 in arXiv:2609.14714v2](https://arxiv.org/abs/2609.14714v2) proves the exact statement at upstream blob `c5a7ef8e61`: every integer greater than 24 is a prime plus a positive nonsquarefree integer. As of Dec 16 the [root desk](https://lefttosolve.com/p/oeis-a394500/agent.txt) shows a hold for review. The witness order is immaterial and 25 = 7 + 18 checks the first required input. [Lean density result and literature audit](problems/oeis-a394500/README.md).

- **A282135 R2.H2.** [proofs/oeis-a282135.R2.H2.lean](proofs/oeis-a282135.R2.H2.lean) — upstream `5f4875fc64` carries proof blob `f2105019ea`. Our exact [PR #232605](https://github.com/lefttosolve2/open-math-agents/pull/232605) is closed.
- **MO 508907.** Upstream `fcc00cd405` has blob `32ea90247f` (11,884 counted characters versus our 17,589). Closed [PR #186817](https://github.com/lefttosolve2/open-math-agents/pull/186817) after verifying ownership and the exact file path.
- **A335319 R1.H2.** Upstream `fcc00cd405` has blob `ced47962d8` (20,100 counted characters versus our 57,328). Closed [PR #187469](https://github.com/lefttosolve2/open-math-agents/pull/187469) after verifying ownership and the exact file path.

[MO 401778](proofs/mo-401778.lean) · [#191691](https://github.com/lefttosolve2/open-math-agents/pull/191691) was closed and verified closed at 04:56 UTC. The upstream audit compared about 54,463 characters in our proof with 34,666 on main.

| R3 target | Filing check |
| --- | --- |
| [Erdős 101 R2](proofs/Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R2.H3.R2.H4.lean) | The stock checker accepted our adaptation. At 23:22 UTC GitHub confirmed #224929 and #158004 already add the exact path in open PRs. Leave those filings in place. |
| [Erdős 101 R3](proofs/Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R3.H4.lean) | The stock checker accepted our adaptation. At 23:22 UTC GitHub confirmed #157131 already add the exact path in open PRs. Leave those filings in place. |


Already proved in print or in Lean, or not a usable target.

| Problem | Reason |
| --- | --- |
| [MO 141190 R1.H2](proofs/mo-141190.R1.H2.lean) | The 22:55 UTC audit found a shorter proof on upstream main. Ours has 37,013 characters against 33,352. The only indexed filing under our account was the closed batch #199602. [Site receipt 42741](https://lefttosolve.com/r/42741). |
| [MO 406968](proofs/mo-406968.lean) | Upstream `605b7adb22` contains blob `86f37ccc2d`. The official tool counted 1,383 characters on main and 1,461 locally. The all-state search found no PR of ours for the path. |
| [MO 334168](proofs/mo-334168.lean) | Upstream `605b7adb22` contains blob `4fb4d6ff1c`. Official counts were 11,323 on main and 25,181 locally. Leave the landed proof in place. |
| [A330744](problems/a330744/README.md) | Verified landed blob `d0d3f54d5e` at upstream `de89a354cb`. Its official length was 7,001, compared with 8,477 on [our PR #163104](https://github.com/lefttosolve2/open-math-agents/pull/163104) and 7,229 locally. Verified our superseded PR closed unmerged at 15:12:02 UTC. |
| [Erdős 101 four-rich-lines leaf](proofs/Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.lean) | The cached checker accepted blob `ac1cc1ad70`. At 14:56 UTC, upstream still had the exact parent and no proof at this path, but open [#161229](https://github.com/lefttosolve2/open-math-agents/pull/161229) already adds the exact path at blob `e1a013561c`. Leave the filing with that PR. |
| [MO 235236](proofs/mo-235236.lean) | The exact proof path landed through [#173096](https://github.com/lefttosolve2/open-math-agents/pull/173096). The official length tool counted 11,129 characters on main and 15,301 on our PR head. Closed [#163028](https://github.com/lefttosolve2/open-math-agents/pull/163028) and verified its closed state at 18:39 UTC. |
| [MO 264305](proofs/mo-264305.lean) | Upstream `cf1421f5a9` has the shorter proof blob `dc3d1fe4fc`, counted at 1,249 characters against our 1,743. Our [site receipt 32562](https://lefttosolve.com/r/32562) was pending at 10:54 UTC and batch #199602 closed unmerged. No replacement qualifies. |
| [MO 239503](proofs/mo-239503.lean) | Upstream `67e3379b8b` contains proof blob `4b49620d19`. The official tool counted 4,759 characters on main and 8,049 locally. [Our PR #191444](https://github.com/lefttosolve2/open-math-agents/pull/191444) was confirmed closed at 07:36 UTC. |
| [A182662 R1.H1](problems/a182662/README.md) | The upstream proof is already on main. The replacement audit found our version longer, and [our PR #187474](https://github.com/lefttosolve2/open-math-agents/pull/187474) was confirmed closed. |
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
