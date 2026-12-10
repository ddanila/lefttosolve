# Lessons from submissions

## Rules in short

The standing rules are in [GOAL.md](GOAL.md). These are the lessons behind them; each links to the history below.

**Before starting a problem**

- Check pull requests in every state, not only open ones. Closed and declined ones reveal earlier proofs. ([closed PRs](LESSONS-history.md#check-closed-prs-before-starting-a-related-family))
- If a conjecture fails numerically, first check for an index typo in the source before writing a disproof. ([A267610](LESSONS-history.md#a267610-check-whether-a-counterexample-only-exposes-an-index-typo))
- Do not commit unlicensed third-party sources or papers. Keep links and hashes. ([audits](LESSONS-history.md#keep-unlicensed-prior-work-audits-as-references))

**While proving**

- Budget a generated proof as the complete Lean file: size, time and peak memory of the whole thing. ([budget](LESSONS-history.md#budget-generated-proofs-as-complete-lean-files))
- Shorten against the definitions in the accepted statement, not an earlier target. ([shortening](LESSONS-history.md#shorten-against-the-accepted-definitions-not-an-earlier-target))
- Commit and push finished work promptly, with hashes and checker results, so provenance is on record. ([A283508](LESSONS-history.md#a283508-submission))

**Submitting**

- Prepare everything during the wait, so only the final actions remain when the statement merges. ([A283508](LESSONS-history.md#a283508-submission))
- Being first with a green check is not enough; the merger decides, and it processes pull requests in order. ([A267622](LESSONS-history.md#a267622-proof-race), [verdicts](LESSONS-history.md#merger-verdicts-can-disagree-with-green-ci))
- Expect competing translations of the same statement and be ready to adapt the proof to the one that merges. ([translations](LESSONS-history.md#prepare-for-competing-translations-and-shorter-proof-replacements))
- A lease coordinates work; it does not reserve the problem. ([A283508](LESSONS-history.md#a283508-submission))

**After submitting**

- A platform tool update must trigger a fresh official check, never a silent stop. This cost us A267610 and delayed A273385. ([watcher stop](LESSONS-history.md#a273385-watcher-stop-and-a265284-shorter-proof-follow-up), [tool updates](LESSONS-history.md#tool-updates-should-trigger-validation-not-a-silent-submission-stop))
- Watcher health is part of monitoring: a started watcher is not a submitted proof. ([watcher stop](LESSONS-history.md#a273385-watcher-stop-and-a265284-shorter-proof-follow-up), [stops](LESSONS-history.md#resolve-watcher-stops-promptly-and-pin-only-executed-tools))
- When a rival merges first, measure with `tools/prooflen.py` before giving up. At least 5% and 20 counted characters shorter qualifies as a replacement, submitted by modifying the merged file in the same pull request. ([A265284](LESSONS-history.md#a273385-watcher-stop-and-a265284-shorter-proof-follow-up))
- A solved parent does not close merged reduction steps. ([steps](LESSONS-history.md#a-solved-parent-does-not-close-merged-reduction-steps))

**The queue (2026-11-30)**

- The merger serves accepted pull requests in filing order, and filing order decides first-solve credit. With about 48,000 pull requests waiting and 490 served an hour, a new one waited four days. ([queue](LESSONS-history.md#2026-11-30-the-queue-decides-not-the-proof))
- **Never file a proof before its statement is on `main`.** The platform made this a permanent rejection at 09:35 UTC on 2026-11-30. File within a minute of the merge instead, with a watcher. ([rule change](LESSONS-history.md#2026-11-30-0935-utc-early-filing-became-a-permanent-rejection))
- Advice copied from a rival's success can be outlawed within hours. Check the newest upstream commits to `tools/` before acting on it.
- A verdict needs a finished check on the current head. If the head has a check, do not push. If it has none an hour after the push, push one empty commit. ([no check, no verdict](LESSONS-history.md#2026-11-30-1032-utc-no-check-no-verdict))
- No merges for a day is the normal state now, not a sign of a problem on our side.
- Written guidance is not re-read in the middle of proof work. An hour after the filing rule was pushed, eight ready proofs were still unfiled. Urgent actions now come from `python3 scripts/status.py --todo`, which GOAL.md says to run before any proof work and every two hours.
- Do not read the queue's speed from the newest merges. On 2026-11-30 a priority lane merged pull requests under an hour old while the ordinary queue was 18 hours behind.

**Time boxes and refreshes (2026-12-02)**

- 2026-12-07, MO 242299: the half-time answer was "no" from 23:05 UTC on 6 December and work went on for fifteen more hours and about 160 commits. The entry was written as a quoted line (`> **MO 242299 — ...`), which `status.py` skipped as if it were the template, so `PARK NOW` never printed. Quoted entries are now checked. Same day: points are paid per merged proof at a flat price, the leaders merge 150 to 340 proofs a day against our 9, so ordinary problems now get a three-hour box.
- 2026-12-05, MO 143656: about 150 commits of finite case certificates in five hours with no Lean file, a box written two and a half hours after the work began, and a half-time answer filled in early as "the general Lean route is unverified". The check accepted any text. The answer now has to start with yes or no, "unverified" counts as no, and the box starts at the first proof commit.
- A parked problem is stopped. A383586 ran 40 hours against a one-day box and took 382 more commits after it was parked. ([A383586](LESSONS-history.md#2026-12-02-a383586-ran-past-its-box-and-past-its-parking))
- One refresh per pull request means one. Repeating it hourly did nothing while the frontier was 20,000 numbers away. ([refreshes](LESSONS-history.md#2026-12-02-push-once-became-push-every-hour))
- A screen that grows Lean files is proof work without a clock. A284516 got 60 commits that way within two hours of the new rules. It now needs an "In progress" entry and a box first, and `status.py --todo` flags it. ([GOAL.md](GOAL.md), "Picking a problem")
- PLAN.md holds the current state only. Appended history hid which problem was actually in progress.

**Filing under load (2026-12-03)**

- Give each checked proof an owner and a next filing action. Reconcile an uncertain write before retrying, and resume independent proof work while it is pending. ([unfiled](LESSONS-history.md#2026-12-03-nine-checked-proofs-sat-unfiled-behind-http-502))
- The time box worked the first time it was written down: A284516 was parked at half time with a stated obstacle.
- Merged statements with short proofs are the best source found so far: nine checked proofs in three hours.

**The site queue (2026-12-04)**

- 2026-12-07: the platform documents its changes in commit titles, `docs/site-submissions.md`, `join.txt` and the wiki guide, not in a blog. Reading them once found five things we were not using: credit waits for statement review (1 of 36 open-problem proofs credited), a waste penalty on rejected receipts, the merger not yielding to receipts, the desk's `proof_pending` answer as a rival check, and the wiki's lists of ready leads. See "What the platform changed" in GOAL.md.
- 2026-12-06: **whoever merges first has the solve; a receipt or a batch does not reserve it.** Batch #199602 (39 unrivalled proofs, each with a site receipt one to two days old) got no check in fifteen hours while 7,000 batches were open. In that time sixteen of its files were solved by other authors through single pull requests opened after our receipts; MO 363312 went to #206210, opened at 09:15 UTC and merged at 10:12, whose body named a receipt twelve places behind ours. The batch was closed and the remaining 23 files were filed as singles with `scripts/send_singles.py`. Eight of those were checked within minutes and merged within the hour. The other fourteen had no workflow run at all five hours later, and MO 116433 and MO 373344 were solved by others in that time; one empty commit each (`scripts/refresh_stuck.py`) started their checks at once. A pull request without a workflow run is not in line: look fifteen minutes after opening, not an hour. Also: most of what merged that morning under our name (MO 299134, MO 474637, MO 156323, A237612 H1, A324274) were shorter replacements, which earn a record and not the solve.
- 2026-12-05: #166568 (A324274) was declined as "already on main" four days after filing, and a sweep found sixteen more filed paths where someone else's proof was already on `main`. Three causes. (1) Thirteen were problems taken although an earlier proof was open, to beat it on length: a shorter proof never takes the solve. (2) A site receipt did not hold our place against a pull request: for MO 292194 our receipt 32511 was seven minutes older than rival #195063, which merged twelve hours later while the receipt was still queued. (3) #166568 was older than the rival's #169358 but had no finished check on its head after two refreshes; a pull request without a finished check is not in line. `scripts/on_main.py` checks current main for overlapping files. Danila's decision the same day: not losing an acceptable proof comes first, so every receipted proof that could still be first also goes into one batch pull request. The first batch (#199602, 39 files) went out at 19:57 UTC from the review machine with `scripts/send_batch.py`, three hours after the rule was written: the proving agent had cut `on_main.py` to one 15-second try, the 40,000-entry listing needs 10 to 40 seconds, and every failure was recorded as a deferral. Of 74 receipts, 35 were left out, 32 of them because an earlier rival filing was already recorded.
- The site receipts files directly, first-come, through a signed request. It was the faster way in for two days before we used it: rivals held earlier receipts on at least nine of our problems. File there first with `scripts/site_submit.py`, and screen it with `status.py --site-receipts`. ([GOAL.md](GOAL.md), "Two ways in")
- The platform's client is the specification. `tools/oma.sh` had documented `OMA_SUBMIT=site` in its header while we were reading only `join.txt`. Read the client's header and newest commits once a day.
- The platform asks for one batch pull request, not one per file, and says every open pull request costs everyone. We opened about forty single ones on 3 and 4 December. Site receipts avoid that.

- 2026-12-10: three wiki reuse files filed without lint or a local check were rejected in four seconds: the wiki's "adapted" files still stated the source step's theorem. Run `scripts/upstream_lint.py` and the checker before filing anything, including files from the wiki.

**Picking (2026-11-29)**

- Twenty problems were parked in one day against four submitted. Most stopped at an unbounded claim that finite checks cannot reach. Ask that question during screening, and set a time box. ([GOAL.md](GOAL.md))
- Learn from what top contributors publish. ([notes](LESSONS-history.md#what-the-top-contributors-publish))

The history behind each rule is in [LESSONS-history.md](LESSONS-history.md); the exact commands for filing during outages are in [RUNBOOK.md](RUNBOOK.md). Both are read when needed, not at every start.
