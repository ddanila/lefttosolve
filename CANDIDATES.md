# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take a screened root first, then a confirmed tree closure from "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## Leads to screen

Each lead needs the six screens before it can move up. For a scheduled follow-up, write “Next check at YYYY-MM-DD HH:MM UTC.” Add “Next check via GitHub.” if an API read is required.

| Problem | Claim | Known so far |
| --- | --- | --- |
| A279142 R1.H1 and R1.H2.R1.H2 | Prove the eight-step axis shift and the six-step repeat near the origin. | Complement the state at odd times to make the background quiescent. [Lean verifies](problems/a279142/Normalized.lean) the alternating codes 886 and 580 for all neighborhoods, propagation inside the Manhattan ball, and equivalence of even-time shift equalities under normalization. Exact row simulation verified the eight-step axis shift at every eligible cell for times 4 through 1024. [Lean checks](problems/a279142/OffAxis.lean) that the shift fails on the adjacent row at time 12, comparing cell (1, 1) with cell (9, 1) at time 20. A proof that applies the shift to an entire strip would therefore require a different invariant. The naive arbitrary-boundary test found no six-step invariant preserving all nine near-origin cells in the sampled boxes. At 06:31 UTC native upstream `aa1fc13ace` had neither exact proof nor an enclosing proof, and both exact receipt queues were clear. The infinite induction still needs a local invariant. Next check at 2026-12-12 08:31 UTC. [Finite-automaton verification framework](https://aixiv.online/pdf/2611.02474v1) |

Use `python3 scripts/pipeline.py --live` when Ready is low. The generated list in `.oma/pipeline.json` only passes preliminary filters. Check claims, exact PRs including batches, the desk and all six screens before promoting a lead. Aim for three screened choices when available. Start the first sound proof promptly.

Keep rejected candidates in [the dropped archive](CANDIDATES-dropped.md), competing work in [active leads](LEADS-ACTIVE.md) and research in problem notes. Search [old research](CANDIDATES-notes.md) by ID.
