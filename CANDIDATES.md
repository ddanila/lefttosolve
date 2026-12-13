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
| [A065075 R1.H2](https://lefttosolve.com/p/oeis-a065075.R1.H2) | Certify decimal blocks beyond 2,000 for the digit-sum orbit | Main 4348bf0489 contains H1. No rival PR, pending H2 receipt or wiki failure found. The wiki claim timed out again at 00:11 UTC. Reconcile ownership and check the desk before proof work. Next check at 2026-12-13 00:27 UTC. Next check via GitHub. |

Use `python3 scripts/pipeline.py --live` when Ready is low. The generated list in `.oma/pipeline.json` only passes preliminary filters. Check claims, exact PRs including batches, the desk and all six screens before promoting a lead. Aim for three screened choices when available. Start the first sound proof promptly.

Keep rejected candidates in [the dropped archive](CANDIDATES-dropped.md), competing work in [active leads](LEADS-ACTIVE.md) and research in problem notes. Search [old research](CANDIDATES-notes.md) by ID.
