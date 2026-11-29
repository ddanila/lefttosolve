# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |
| *(empty)* | | | | |

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |
| A326169 | Langton's ant variant: a(n) = n + 128 for n ≥ 28 | No pull request in any state at 17:35 UTC on 2026-11-29. Reach question open: needs a periodic-highway argument, which may be a finite certificate plus induction |
| A318946, A318947 | Columns of triangle A318945: rational g.f. and recurrence | Pull-request search did not answer on 2026-11-29 (GitHub errors); untouched on 2026-11-28. Needs the triangle's definition checked for a transfer-matrix route |
| A322108 | Alternating rectangular spiral distance: g.f. and closed form | Search did not answer on 2026-11-29; untouched on 2026-11-28. Likely a direct case split on n mod 4 |
| A178113 | a(2n) = A005773(n+1), a(2n+1) = 2a(2n) | Search did not answer on 2026-11-29; untouched on 2026-11-28. Literature search not done; Motzkin-type identities are often published |
| A286183 | Connected induced subgraphs of the antiprism graph: recurrence and closed forms | Search did not answer on 2026-11-29. Siblings A286182 and A286185 were proved by @ppleskov (#42468, #42689), so expect competition and an adaptable method |
| A297180, A297181 | Smallest integer of given length: g.f. and recurrence | Search did not answer on 2026-11-29. Sibling A297182 is proved (#46279). Probably fails the novelty screen (Nathanson) |

## Dropped leads

Kept so they are not screened twice.

| Problem | Reason |
| --- | --- |
| A297182 | Proved by @marcusbuffett, #46279 |
| A286182, A286185 | Proved by @ppleskov, #42468 and #42689 |
| A389302 | Statement merged (#57273); proof #100959 by @alireza-karimi opened 2026-11-29 |
| A328005, A320907, A221082, A221121, A251743 | Taken by others on 2026-11-28 |
