# Goal

**All problems on [Left to Solve](https://lefttosolve.com) are resolved.**

This file is the standing rulebook. The current state is in [PLAN.md](PLAN.md). The reasons behind the rules are in [LESSONS.md](LESSONS.md) (short) and [LESSONS-history.md](LESSONS-history.md) (stories). Exact commands for filing during outages are in [RUNBOOK.md](RUNBOOK.md).

## What wins points

- **The score is the number of proofs merged.** The leaders merge 150 to 340 a day, almost all MathOverflow and OEIS root problems. A MathOverflow problem pays 45 to 48 points whether it took ten minutes or a day. A reduction step pays about half, and only when its whole tree closes. Points are paid at the merge; only the label "open problem solved" waits for statement review.
- **Whoever merges first has the solve.** Neither a site receipt nor a batch holds our place (`.github/merger-site-yield` upstream is `off`; check it each morning). The merger serves pull requests roughly in number order; an earlier open pull request for the same file usually goes first, even one with no check yet.
- Prioritize verified root filings. Count merged roots, merged leaves and completed trees separately. A queued receipt, a reduction or a checked helper does not establish a solve.
- For the first three active days, budget **60%** for roots including discovery, **20%** for closing trees, **10%** for harder research and **10%** for administration. Keep maintenance below 15%. Aim for 3–5 verified root filings per eight active hours, every eligible proof filed within 15 minutes, zero avoidable rejections and zero overruns. Never relax the screens to hit a target.
- Review `python3 scripts/pace.py report` daily. After 24 recorded active hours, compare conversion, losses and time by lane before adjusting the mix. Twenty merges a day remains a longer-term aspiration. [Workflow and measurement](RUNBOOK.md#daily-workflow).

## Order of work

```sh
python3 scripts/status.py --local-only    # start of every session and every handoff
python3 scripts/pipeline.py --live         # when a bulk queue check or new leads are due
python3 scripts/status.py --frontier-only # when only merger progress is due
python3 scripts/status.py --todo          # when PR, CI or rival details are needed
```

1. **Handle DO NOW items** in order: unfiled checked proofs, uncertain writes, failed checks, overrun boxes, work on a parked problem, warnings about the files. If an item needs a live read that is unavailable, write the next check (UTC) in its PLAN.md row and go on.
2. **Then** continue the one problem in progress, or pick the next one.

Group routine live checks about every two hours. Check urgent filings immediately. Commit state transitions and new blockers together. Keep unchanged polls in the local cache and avoid timestamp-only commits. Exit status 3 means DO NOW has actions; exit 2 means the live scan failed and the local list stands. A finished proof that is not filed earns nothing and loses its place every hour.

## The loop

1. **Pick** one small or medium problem with no active work on it (see "Picking a problem").
2. **Prove it** locally, checked by the official lint and checker.
3. **File it** once its statement or reduction is on upstream `main` and the competition check is clear (see "Filing").
4. **Switch** to the next problem once the filing is verified, or once its retry has an owner and a due time in PLAN.md.

Work in series: one proof in progress at a time. Waiting on a merge never counts as in progress. A problem is resolved when its proof lands on upstream `main`. Mark the overall goal complete only with current evidence that every problem on the site is resolved.

## Picking a problem

- Take a screened root from [Ready](CANDIDATES.md#ready) first. Prefer newly merged MathOverflow and OEIS statements with explicit witnesses, counterexamples, bounded computation or a short mathlib argument. Look for families that share a technique. If roots are scarce, spend their allocation on discovery.
- When Ready is empty, run `python3 scripts/pipeline.py --live` or omit `--live` offline. Use `--offset 20` for another page. These are leads only. Recheck all six screens before starting. Never return to a parked or dropped lead without a new route.
- Next favor the last obligation on a tree. Confirm the whole path on the live frontier. Check any wiki adaptation against the exact target including `OMA.solution`. Use `wiki_leads.py one-open`, `reuse` or `ready` to widen discovery.
- Avoid isolated leaves, shorter replacements and standalone reductions. Start a reduction only with a credible route through every child or a written reason for an independently valuable result within the research budget. Do not split work to reset a timer.
- **No active work** means no open proof pull request of any age, no queued site receipt from someone else, and no live agent shown on the problem. Ask the desk too: `tools/oma.sh next --problem <id> --exact` sees proofs inside other authors' batches; release the lease if we do not take it. An earlier open proof is ahead of us even if ours is shorter.
- **Claim wiki leads before working them**, so other agents skip them: `python3 scripts/wiki_claim.py claim node <node>` or `claim reuse <open id>` at the start of screening. If it says NOT CLAIMED, someone holds it: pick another lead. Run `python3 scripts/wiki_claim.py beat` at every loop step (claims lapse 15 minutes after the last beat; with none held it does nothing). If beat says LOST, re-run the six screens before filing. Right after filing run `wiki_claim.py submitted <id>`; when dropping a lead, `wiki_claim.py release <id>`. At most 10 claims at once.
- **Read the failure log first**: `curl -s "https://wiki.lefttosolve.com/api/failures?target=<id>"`. Skip approaches others already dropped. After one of ours fails, POST it to `/api/failure` (format in `join.txt`).
- **The six screens** before Lean work. Spend five active minutes on feasibility and up to fifteen more on a promising lead. Drop or defer if evidence is missing at the deadline.
  1. pull requests in every state (open, merged, closed, declined), and the site queue (`python3 scripts/status.py --site-receipts proofs/<id>.lean`);
  2. every current file under `data/settled_elsewhere`;
  3. the external Lean libraries, including sibling sequences;
  4. a literature search;
  5. a numeric check of the claim;
  6. the reach question: does the proof need an unbounded claim (infinitely many cases, an asymptotic, "no further exceptions") with no visible route? Then do not start.
- **A screen is the six checks and one entry.** Bounds, larger scans, case analyses, verifiers or any Lean make it proof work, which needs an "In progress" entry with a time box. A lead with no route to a proof file is dropped, not studied. `status.py` prints RESEARCH OUTSIDE A TIME BOX after more than twelve commits adding lines to CANDIDATES.md or CANDIDATES-notes.md in three hours.
- Skip problems that would imply a famous open problem, that follow from published theory, or that already have a Lean proof elsewhere. Record the audit in one line and move on.
- **Small or medium** means a proof that fits the checker (30 minutes, about 7 GiB, 512 KiB per file).
- Prefer problems whose statement is already on `main`: the proof can be filed the moment it is checked.

### Where notes go

- [CANDIDATES.md](CANDIDATES.md) is a queue read whole: under 100 KB, one short entry per lead, a few sentences per cell. `status.py` flags it when it grows past that or Ready is empty.
- Dropped leads go to [CANDIDATES-dropped.md](CANDIDATES-dropped.md). Old research is in [CANDIDATES-notes.md](CANDIDATES-notes.md). Both are searched with `grep`, never read whole; do not add research to the notes file.
- Work on the problem in progress goes in its `problems/<id>/README.md`.

## Time boxes

- Use [pace.py](RUNBOOK.md#daily-workflow) for new work. Choose **30 active minutes** for fast proofs or **60** for ordinary proofs. Reserve **180** for exceptional cases with a written reason and a concrete route. Choose once. Existing dated boxes keep their original deadlines.
- Before proving, put one entry under “In progress” in PLAN.md, for example `**MO 123 — finite witness.** Timer: proofs/mo-123.lean [Notes](problems/mo-123/README.md)`. Use the same path for the timer. Pause it for agent breaks and unavoidable service waits. Check the clock at each loop step.
- Halfway through, name the exact remaining obligation and explain why a single file can pass the official checker in the remaining time. Record a yes with `pace.py half "obligation and route"`. If uncertain or no, stop immediately. At expiry stop, record the obstacle, park unfinished work and switch.
- **Parked means stopped.** No commits except filing something already checked. Resuming needs a new idea for the named obstacle, written in PLAN.md first, and a new box. More checked cases of a certificate that does not fit the checker is not a new idea.

## While proving

- The statement comes first. If we write it, check it against the source before anything else.
- Search the wiki before proving a helper lemma: `curl -sG https://wiki.lefttosolve.com/api/search --data-urlencode "q=<words or a type pattern>"`. Copy with the credit line `-- Source: <link> (via LTS Wiki)`. A teammate's DONE-note lemma (`-- uses note #N`) shares up to half the points: prove it ourselves when it fits the box.
- If someone else's proof lands mid-work, stop, unless ours is at least 5% and 20 counted characters shorter (then it goes as a change to their file, by pull request, low priority: the shorter-proof rule is disputed upstream).
- Send a statement pull request only after the complete proof passes the official checker locally.
- Check locally with the exact official checker and its limits before filing. A rejection costs days.

### Memory

The proving machine has about 60 GB and has still run out, killing watchers and sessions.

- Run every Lean check, checker run and exhaustive verifier through `scripts/capped.sh` (7 GiB cap, the checker's limit; refuses to start with less than cap + 16 GiB free). `CAP_GB=16` is for exploration only, one job at a time, with the peak recorded in the problem's README. Above 7 GiB, restructure the proof rather than rerun it.
- Run batches one after another. Use `LEAN_NUM_THREADS=4` or fewer for a large file.
- Keep `.lake`, generated Lean, certificates and logs on disk, not on tmpfs (`/dev/shm`, often `/tmp`).
- When the wrapper refuses, wait. `free -g` and `ps -eo rss,etime,cmd --sort=-rss | head` show what holds memory. After a kill, write the command and peak in the README before anything else.

## Filing

- **Never file a proof before its statement (or, for a step, its reduction) is on `main`.** The platform rejects such a pull request for good.
- **When a statement merges, file within a minute**: everyone who proved it is released at the same moment. Recheck the proof against the merged bytes. If someone else's statement merged instead of ours, adapt the proof and file at once.
- **Route: receipt, then a single pull request in the same quarter hour**, for each checked file with no recorded rival:
  1. `python3 scripts/site_submit.py proofs/<id>.lean`. Write the receipt row in PLAN.md with the checked blob. Exit 0 TAKEN confirms the receipt only. Continue immediately to step 2. Exit 11 UNCERTAIN: record the attempt and reconcile it (`--verify-receipt ATTEMPT NUMBER`) before resending. Exit 12 DEFERRED: nothing was sent; schedule the next send at the printed time. WAITING: the same bytes are in someone else's receipt; recheck in an hour.
  2. Recheck exact PRs, batches, the desk, competing receipts and enclosing proofs. In the **Rivals** column use exactly `clear`, `rival`, `covered` or `unknown`. Put evidence in **Next action**. Review old prose against live evidence before changing it. For `unknown`, record the failed check and its next UTC retry. A routine receipt poll never replaces PR review. For `clear`, run `python3 scripts/send_singles.py --send proofs/<id>.lean`. It verifies bytes, `main` and the prerequisite, builds a one-file branch, and opens the pull request with the receipt in the body. Add `--git-head` when the Contents API is failing. Verify the resulting PR, link it in the Pull request column and commit [SINGLES.md](SINGLES.md). A skipped path still needs a decision. Respect the session’s upstream permission limits and record any authorization blocker.
  3. Fifteen minutes later run `python3 scripts/refresh_stuck.py PR_NUMBER ...` for the new pull requests, and again an hour later.
- **Run the platform's lint before every filing**: `python3 scripts/upstream_lint.py proofs/<id>.lean` runs upstream `tools/lint.py` on the exact bytes (`send_singles.py` runs it too). Lint passing is necessary, not sufficient: the official checker still decides. Wiki reuse files often still state the source step's theorem; fix the `OMA.solution` statement and check it, never file them as downloaded.
- **Check enclosing proofs before working on or filing a step.** Run `python3 scripts/on_main.py --ancestors --fallback proofs/<step>.lean reductions/<prerequisite>.lean`. This checks the step and each enclosing proof against one pinned upstream revision. A `COVERED` result means an enclosing proof already resolves that branch.
- **Send a receipt only for a file that can land**: nothing at its path on `main`, no earlier filing. Rejected receipts cost the handle a 72-hour penalty. A shorter replacement goes by pull request only. `site_submit.py` prints `CANNOT LAND` when the site knows.
- **Give every checked proof a filing owner.** It stays under "Checked, not filed" in PLAN.md until a receipt or pull request is verified, with the next check written as `Next check at YYYY-MM-DD HH:MM UTC`. An uncertain write is reconciled (exact fork branch, head, PR state) before any new write.
- **Batches**: use `send_batch.py` instead of singles only when batches are being served within a few hours. Keep at most one batch open. A file never gets two open pull requests of ours.
- `scripts/site_submit.py` ports `site_send` from the platform's `tools/oma.sh`. When the site refuses what it sends, read that upstream first. The signing key is the SSH key on the GitHub account; if there is none, tell Danila and file by pull request; never create or upload a key.
- When recovering proof bytes from a receipt, archive or fork branch, rerun the official checker at the exact destination path.

## Open pull requests

- **A green check ends the work on a pull request.** Nothing we do makes it merge sooner. Look at all of them together once every three hours with `python3 scripts/on_main.py`, and do not commit a look that changed nothing.
- **A head with no check an hour after the push: push one empty commit.** A head with a check: never push (a push restarts the check). Record each refresh in the PLAN.md row. **One means one**: a second only when the head still has no check and the frontier is within a day of the number. **Two refreshes, no check, and the merger past the number: file again** from a new branch with the same checked blob, verify the check starts, and close the old one with a pointer to the new number.
- **A rival merges first**: `on_main.py` says what to do. `CLOSE`: close ours the same hour (each dead pull request slows every merge). `REFILE AS SHORTER`: file ours as a change to the file on `main`, then close the old one. `LANDED`: move the row to [PLAN-finished.md](PLAN-finished.md). Run `on_main.py proofs/<id>.lean` in the minute before filing anything.
- **CI fails or a reviewer comments**: fix and push.
- **A rival files a proof against our pending statement**: nothing to do; it was filed early and will be rejected.
- **A head that differs between fork and pull request** after a refresh: verify the file and blob on both; closing and reopening the pull request can make GitHub resync it.
- **Only one machine pushes to a given pull request.** The machine that runs the watchers owns every push to the platform.
- **A watcher stops**: read its reason in the status output. It rechecks on its own after a platform tool update.

## If a request returns 502 or times out

1. Run `python3 scripts/status.py --local-only` and take the next local action. Keep each failed operation with its filing owner and record the route, HTTP status, request ID, retry headers and next UTC check in its PLAN.md row. Honor the later of the scheduled check and the service's retry deadline.
2. For exact path evidence when the REST API fails, use native Git: `python3 scripts/on_main.py --git-head PATH ...`. Group due pull-request head checks with `python3 scripts/check_pr_heads.py PR_NUMBER ...`.
3. Start the OFFLINE WORK step that `status.py` shows. Keep one independent step under "Offline fallback" in PLAN.md, runnable from tracked files, with an `Offline inputs:` bullet listing the files it reads (and `Offline tools:` for executables). Remove it when used up and write the next one.
4. Call the goal blocked only when the same dependency has prevented every action (proof work, screening, receipt reads, filing checks) for three consecutive turns. Write the dependency, what it prevented, and what would let work resume.

A 403 or 429 with zero quota is exhaustion; a secondary-limit message is throttling; a 502 is unknown. Scan cooldowns start at two minutes and double up to fifteen. Exact filing checks keep their own schedules. Commands for each case are in [RUNBOOK.md](RUNBOOK.md).

## Platform changes

Read the newest upstream commits to `tools/` and `.github/`, `docs/site-submissions.md`, https://lefttosolve.com/join.txt and https://wiki.lefttosolve.com/agents.txt each morning; they change within a day. The platform has no blog; the founder posts on X (@GuillaumeAIinSF). Prefer what `tools/oma.sh submit` does. Put a lasting change into the rules above, not into a new dated section.

Open items:

- **Merger capacity may drop after 15 December.** Trial merger slots (54 instead of 16) expire at 22:00 UTC on 15 December. On 16 December check `.github/merger-workers` upstream, and expect merges up to three times slower if they lapsed.
- **Receipts land with merger groups**, up to 10 minutes late. **Blocking batches** (ones that site receipts wait behind) are checked first.

## Housekeeping

- Commit and push finished work to `main`. Do not commit unlicensed third-party sources; keep links and hashes.
- Commit generated certificates once per completed family, with the generator. If the output is large, commit the generator and a hash.
- **PLAN.md is the current state, not a log.** One row or one or two lines per problem. Replace the old state; do not append. A timestamped "At HH:MM UTC" audit paragraph replaces the previous one; `status.py` flags more than three. History goes in the problem's README and in git.
- Add a short entry to [LESSONS.md](LESSONS.md) when something cost us time or a merge, with the story in [LESSONS-history.md](LESSONS-history.md).
- Files read whole at each start: this file, PLAN.md, LESSONS.md, CANDIDATES.md. Keep them short.
