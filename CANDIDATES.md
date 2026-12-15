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
| [Lonely Runner H2](problems/lonely-runner-h2/Weighted.lean) | Finish packaging: 23 of 24 child modules verified for p=31 | Parked 2026-12-09 only on packaging the normalized cases within checker limits. Finite, named obligation. Rerun the six screens; one 60-minute box, no extension without a checked 24th module. |
| [Erdős 470 fixed-prime branch](problems/erdos470/platform/) | Finish the 8 unfinished nonempty first-factor groups | Official checker already accepted the reduction, four descendants and leaves for primes 43 and ≥47. Needs a replay packaging that bounds memory per leaf. Finite. Rerun the six screens; one box. |

Use `python3 scripts/pipeline.py --live` when Ready is low. The generated list in `.oma/pipeline.json` only passes preliminary filters. Check claims, exact PRs including batches, the desk and all six screens before promoting a lead. Aim for three screened choices when available. Start the first sound proof promptly.

Keep rejected candidates in [the dropped archive](CANDIDATES-dropped.md), competing work in [active leads](LEADS-ACTIVE.md) and research in problem notes. Search [old research](CANDIDATES-notes.md) by ID.
