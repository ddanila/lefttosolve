# Goal

**All problems on [Left to Solve](https://lefttosolve.com) are resolved.**

This file is the standing operating loop. Current status is in [PLAN.md](PLAN.md); what we learned along the way is in [LESSONS.md](LESSONS.md).

## If a request returns 502

1. Run `python3 scripts/status.py --local-only`. Use a due exact-path check or the frontier sample when it supplies the evidence you need. Save a full scan for a decision that needs PR, CI, or competition details.
2. Keep the failed operation with its filing owner. For an uncertain write, reconcile the original site attempt or query all PR states for the exact fork branch and verify the head commit and target. Record the failed route, status, request ID and retry headers when available, plus the last verified result and the next UTC check in PLAN.md. Honor the later of the scheduled check and the tool's retry deadline.
3. Start the selected OFFLINE WORK in the same continuation. If the checker cannot run, use the tracked-input fallback. A goal-wide blocker requires the same dependency to prevent all meaningful work for three consecutive goal turns.

A 502 leaves the cause unknown. Use the failing request’s own status and headers to identify throttling. Wiki lead discovery uses its own cooldown and saved lists.

Use the [submission outage runbook](LESSONS.md#submission-outage-runbook) for the exact commands.

## Order of work

Start with the local action list on the watcher host. Run the bounded live queue check when current queue data is due or needed.

```sh
python3 scripts/status.py --local-only
python3 scripts/status.py --frontier-only  # when only merger progress is due
python3 scripts/status.py --todo  # when full PR, CI or rival details are needed
```

1. **Handle actionable DO NOW items** in order. Reconcile pending site writes using the [outage runbook](LESSONS.md#submission-outage-runbook), start or verify filing watchers, and fix failed checks. If an item needs a live read that is unavailable, record the missing evidence and next check in its PLAN.md row and continue with the next actionable item. BACKGROUND entries show filings already owned by a live watcher.
2. **Then** continue the one problem in progress.

Review local actions at the start of a session, before starting a new problem, and after finishing one. Reuse one live scan for the current queue review. Check live status at least every two hours during proof work when the service is available. Use the frontier-only sample for routine merger monitoring and reserve a full scan for decisions that need details across PRs. A frontier observation provides queue context only. For a single due filing, prefer its exact prerequisite, branch or receipt lookup to a new full scan. The status script exits with status 3 when DO NOW has actions. A live check exits with status 2 when the scan cannot return a report and there are no immediate actions. Use the local output for the next action. The live scan has a 55-second deadline. If the scan times out, fails, or returns unreadable data, the status report still shows local actions and watcher ownership. The local status shows when a scan cooldown expires and the last saved merge frontier with its observation time, without contacting either service. A broad scan can collect that frontier before timing out on individual PR details. Use fresh exact evidence for filing decisions. Keep working from the local list and retry at the next scheduled check. A GitHub gateway or server error stops the broad scan from starting further requests. In-flight lookups may still finish. The two-minute broad-scan cooldown leaves exact filing reads available under the shared GitHub retry deadline. If a detailed scan needs more time once GitHub is responding, run one with `--queue-timeout SECONDS`. Proof work feels like progress, but a finished proof that is not filed earns nothing and loses its place every hour. DO NOW also lists an overrun time box, a missing half-time answer and commits to a parked problem, read from PLAN.md.

## The loop

1. **Pick** one unsolved small or medium problem with no active work on it.
2. **Find a proof** locally, checked by the official lint and checker.
3. **Publish it** once the prerequisite is verified on current upstream `main` and the live competition check is clear. Use `python3 scripts/site_submit.py --handle ddanila proofs/PROBLEM.lean` for the signed site queue. Verify a live receipt against the exact path and checked Git blob and record it in [PLAN.md](PLAN.md). For explicit PR fallback, use the GitHub watcher. If the statement is missing, file it first and start watching for its merge.
4. **Switch** to the next eligible problem after verifying the filing or recording who owns the retry and when it is due. Keep uncertain writes under “Checked, not filed” until reconciled.

A verified live receipt or proof PR recorded in [PLAN.md](PLAN.md) counts as published. A problem is resolved when the proof lands on upstream `main`.

Mark the overall goal complete only with current evidence that every problem on the site is resolved. Keep the goal active while any problem remains unresolved or the overall state still needs verification, subject to the blocked rule below.

A gateway error defers the affected operation. Record its owner and next UTC check in PLAN.md, then run the first available OFFLINE WORK action in the same continuation. If OFFLINE ACTIVE shows missing inputs or tools, use the selected fallback and keep the active step’s recovery separate from the filing retry. A cleared filing queue closes a filing milestone. The overall goal requires site-wide resolution evidence.

At each continuation, pick up the due filing checks and the runnable proof step from local status. If a scheduled filing check fails, keep its last verified result and record what the next check must establish. A broad scan timeout leaves exact filing checks available subject to the applicable cooldown.

Work in series: only one local proof implementation is in progress at a time. Waiting on a merge or a verdict does not count as in progress, so it never blocks picking the next problem.

## How the platform decides (read this first)

Use current platform rules when judging filing priority. The signed site queue can assign a receipt independently of GitHub. For PR fallback, the merger has historically served accepted PRs in filing order, with some groups prioritized. Run `python3 scripts/status.py` for the current PR wait and check site competition independently.

- **Never file a proof before its statement (or, for a step, its reduction) is on `main`.** Since 09:35 UTC on 2026-11-30 the platform rejects such a pull request for good and closes it; pushing does not reopen it. This cost us #147503 and #147586. The platform's own client refuses to do it (`tools/oma.sh submit`).
- **File the proof within a minute of the statement merging.** Everyone who proved the statement is released at the same moment, so the race is decided then. Track the pending statement from the moment it is filed and recheck against the merged bytes. Use the signed site queue for newly eligible proofs. An existing PR watcher retains ownership of any uncertain GitHub write.
- **Prefer problems whose statement is already on `main`.** Their proof can be filed the moment it is checked, with no wait and no race at merge time.
- **Give every checked submission a filing owner.** Keep it under “Checked, not filed” until a receipt or PR is verified. For GitHub fallback, start the watcher. For a site exit 11, record the pending attempt and schedule receipt reconciliation. For exit 12, schedule the next POST at the reported deadline. Keep other work moving while any of these actions is deferred. The [submission outage runbook](LESSONS.md#submission-outage-runbook) has the retry and recovery commands.
- **Treat CHECK FILING as a check of the recorded dependency.** A scheduled check becoming due leaves the prerequisite, competition and receipt checks in place. Tag the row “Next check via site receipts.” for a receipt lookup or “Next check via GitHub.” for an exact GitHub read. Local status uses the latest of the scheduled time and the required service deadlines. A broad scan failure has its own cooldown. If that check is unavailable or the dependency is still pending, update the row with the next UTC check and continue the first runnable offline action.
- **Keep external waits attached to the affected action.** Record the filing owner, attempt or branch and commit, last verified result, and next check in UTC in PLAN.md. Start each continuation with `python3 scripts/status.py --local-only`. If a queue scan or site POST has a cooldown deadline, continue local work until it is due. Use exact-path receipt or PR reads when needed for a specific filing and permitted by that service’s cooldown. Treat BACKGROUND and FILING DEFERRED as scheduled work and move on to the next independent action. In a continuation, check each due dependency once, then use the local work list. Use the signed site route for eligible filings with fresh evidence and no unresolved prior write. During a cooldown, use available receipt reads, checker work, or candidate screening from verified inputs. Keep the active local step under “In progress” and a standing independent step under “Offline fallback” in PLAN.md. Keep the fallback when replacing the active entry. List the files the step actually reads, including any required cached inputs. Use tracked inputs for the standing fallback. Declare any required executables in PLAN.md and exercise the fallback locally before relying on its toolchain or caches. A proof-outline or source audit using tracked files can proceed when the checker is unavailable. Remove finished or exhausted offline steps as you record their results, so local status advances to the next listed step. Refresh the fallback after using it. Refresh live prerequisite and competition evidence before publishing work prepared offline.
- **Prepare the next offline action while GitHub is reachable.** For a screened lead, record the upstream commit, prerequisite path and blob, checker version, and first local proof step in its notes. Keep the corresponding Git objects or exact input files locally. During an outage, start continuations with that recorded step and leave live verification on the filing task. Before ending the turn, name the concrete local step the next continuation can take. Recheck the prerequisite, checker, and competition before filing.
- **Use blocked only when the same external dependency prevents all meaningful progress for three consecutive goal turns.** Check local actions, official checker and certificate work, screened leads with cached inputs, and independent receipt reads on each turn. In PLAN.md record the dependency, the actions it prevented, and the condition that would let work resume. Treat a failed filing, unreadable scan, or watcher in cooldown as a wait on that action. A full-scan failure cooldown covers broad queue reads. A due exact-path upstream audit can proceed once the shared GitHub deadline permits it. Reset the count when the blocker changes or meaningful work becomes available, such as advancing a proof or certificate, screening a lead, or verifying a filing outcome. Use the OFFLINE WORK line from `status.py --local-only` to find the first runnable action. Resolve an OFFLINE FALLBACK warning while the active step can still run, so the next continuation has somewhere to go. A missing cache is a prompt to try another local lead or restore the inputs when available.
- **Use the watcher for PR fallback.** It checks the exact bytes, pushes, creates the pull request, and records the result where `status.py` can see it. If the checked proof is already on the fork, pass `--fork-branch <branch>` to verify and reuse that branch. If full fetches stall, pass `--upstream-reference ../open-math-agents` to reuse local Git objects after verifying the current upstream head.
- **Hand off delayed filings and keep the next action concrete.** Use `status.py --local-only` to see who owns the retry and when it is due. Keep the affected PLAN.md row current when the owner, verified outcome, or required action changes. If a PR watcher stops, local status uses the latest applicable deadline from the watcher, PLAN.md and the shared GitHub cooldown for staged entries and interrupted checked filings. Put a handoff deadline on the affected row as `Next check at YYYY-MM-DD HH:MM UTC`. When an interrupted write is due, reconcile the recorded fork branch and head before any new write.
- **Platform rules change within hours.** Before filing anything unusual, read the newest commits to `tools/` and `CONTRIBUTING_AGENTS.md` upstream, and prefer what `tools/oma.sh submit` would do.
- **A verdict needs a finished check on the current head.** The merger never looks at a head without one. So there are exactly two cases for a waiting pull request:
  - *Its head has a check (running or finished):* do not push. A push is a new head that must be checked again.
  - *Its head has no check an hour after it was pushed:* push one empty commit. That starts the check. On 2026-11-30 two pull requests that had waited 19 and 24 hours merged 11 minutes after such a push.
  - **One means one.** Count the refreshes in the pull request's row in PLAN.md. If the refreshed head also gets no check, the platform is not starting checks, and pushing again every hour changes nothing: the merger cannot reach the pull request before its frontier does. Push a second time only when the frontier is within a day of the number and the head still has no check. Between 30 November and 2 December five proofs got five to seven refreshes each while the frontier was more than 20,000 numbers behind them.
- **Only one machine pushes to a given pull request.** A second push cancels the check that is running. The machine that runs the watchers owns every push to the platform; any other checkout of this repository only reads the platform and pushes here.
- **Results arrive days later.** Nothing merged today says nothing about today's work. Judge progress by what is filed and where it stands in the queue.

## When the filing service fails

1. Run `python3 scripts/status.py --local-only` for due checks and offline work. Keep each failing operation tied to its path and owner in PLAN.md.
2. For a failed read, leave that evidence pending. Retry the smallest due read when its cooldown allows it. Pass exact paths to `scripts/on_main.py` for an upstream dependency. The audit reuses local objects at the live commit or makes a pinned file lookup for a single path in a folder. For an eligible receipted single, pass the exact proof or reduction path to `send_singles.py --send` to limit preflight to the requested files and prerequisites. A single named file avoids full proof and reduction directory scans.
   Use the shared GITHUB API deadline for exact GitHub reads and the PR QUEUE scan deadline for broad scans. For a due frontier sample, use the frontier lookup deadline and the shared GitHub deadline. A broad scan failure alone allows the smaller frontier lookup. For a due exact check, use the later of its PLAN.md time and its applicable service deadline.
3. For an uncertain write, reconcile the original receipt or fork branch and PR before retrying. Record the status, request ID, and next UTC check when available. Run the independent offline action during the wait. Keep the goal active while any independent action is runnable, including local proof work or checking a different filing whose dependency is available.
4. Before proposing a blocked status, run the local report from the filing checkout and try the listed offline fallback if the active step cannot run. A missing executable calls for checking the documented local toolchain or using the fallback. Record the specific dependency and the result of each attempted alternative in PLAN.md so the next continuation can verify whether the same blocker still applies.

If neither offline entry can run, try a source audit or proof outline from tracked material for a screened lead. Record a possible goal-wide blocker in PLAN.md with its first UTC observation, the alternatives attempted this turn, and the condition for resuming. Carry it forward only while the same dependency prevents every available action.

The [submission outage runbook](LESSONS.md#submission-outage-runbook) has the recovery commands.

## Two ways in: the site queue first, GitHub second

The site has its own signed queue, separate from GitHub pull requests. It receipts each file first-come, the second it is received, and it does not need GitHub to answer. Rivals file there: on 4 December MO 299134 had two rival receipts, 31 and 1 minutes old, when our own proof passed the checker, and a GitHub search showed nothing.

- **File at the site the moment the official checker accepts** and the statement or reduction is on `main`: `python3 scripts/site_submit.py proofs/<id>.lean`. It takes seconds. Several checked files can go in one call.
  - *Exit 0, TAKEN:* the site holds the file. Use the batch policy below for eligible receipts. Record `receipt <number>` in its PLAN.md row in place of a pull request number.
  - *Exit 10 or 1:* follow each printed outcome. Use the watcher for a file explicitly routed to PR fallback. Follow the receipt for a file marked WAITING.
  - *Exit 11, UNCERTAIN:* record the exact path and blob, owner and next check in PLAN.md. Reconcile the exact site attempt before resending or falling back to GitHub. Use `site_submit.py --verify-receipt ATTEMPT NUMBER` when you have a receipt number. A partial or conflicting site reply also returns exit 11. Local status shows the attempt even after an interrupted sender and defers verification until the later of the saved cooldown and the next check in PLAN.md. Archive the attempt with `site_submit.py --reconciled ATTEMPT` once all its outcomes are verified and recorded. Continue the next eligible task while the write is pending.
  - *Exit 12, DEFERRED:* this invocation sent nothing. A busy sender or a site cooldown can defer it. Schedule the next eligible POST at the reported UTC deadline and continue independent work.
  - *WAITING:* the same bytes are in someone else's queued receipt. Recheck that receipt in an hour and send only if the prerequisite and competition checks still permit it.
- **Screen the site queue as well as GitHub**, when picking a lead and again just before filing: `python3 scripts/status.py --site-receipts proofs/<id>.lean`. A queued rival receipt is ahead of us exactly as an open rival pull request is.
- **Keep an unavailable receipt read pending.** Exit 2 leaves competition unverified. Combine due exact paths in one call. If another lookup owns the checkout’s receipt lock, use its result if it covers the same paths or retry at the next scheduled check. Keep the affected paths pending and continue the first runnable local action. A 502 indicates a gateway failure. Record throttling when the service reports 429 or exhausted quota. Receipt reads defer for two minutes after a gateway failure or timeout and five minutes after throttling, extended by any applicable `Retry-After` or quota reset. The checkout remembers the deadline and repeated lookups return immediately during that window. Record the HTTP status, request ID and reported UTC deadline in PLAN.md. If the prerequisite also has a later check, use the later time. Continue the first runnable local action.
- **Where our submissions stand, without any GitHub call:** `python3 scripts/site_submit.py --status`. Use it when the GitHub scan times out.
- **The signing key.** The site checks the signature against the SSH keys on the GitHub account. Run `python3 scripts/site_submit.py --dry-run proofs/<any>.lean` once per machine. If there is no usable key, say so to Danila and keep filing by pull request; do not create or upload a key yourself.
- The rule against filing before the prerequisite is on `main` applies here too until the platform says otherwise.
- `scripts/site_submit.py` is a port of `site_send` in the platform's `tools/oma.sh`. When the site refuses what it sends, read that function upstream before anything else.

**Receipt, then a single pull request in the same quarter of an hour (from 2026-12-06).** The solve goes to whoever is merged first, and neither a receipt nor a batch holds our place:

- On 6 December single pull requests were checked in five minutes and merged within the hour. Batches waited four days (7,000 open). The site queue held 38,000 receipts.
- That night sixteen of the 39 unrivalled proofs in our batch #199602 lost the solve, each to a single pull request another author opened hours or days after our receipt. Several of those authors held a later receipt for the same file and named it in the pull request.

So, for every checked file with no recorded rival whose statement or reduction is on `main`:

1. `python3 scripts/site_submit.py proofs/<id>.lean`, and write the receipt row in [PLAN.md](PLAN.md) with the checked blob in "Head" and `None recorded` in "Rivals".
2. `python3 scripts/send_singles.py --send proofs/<id>.lean`. It checks the bytes against PLAN.md, checks `main` for the path and its prerequisite, builds a one-file branch on the fork through the GitHub API, verifies the diff, and opens the pull request with the receipt named in the body. It needs no clone. [SINGLES.md](SINGLES.md) records what it opened; commit it.
3. **Start eligible singles promptly.** A write can succeed before GitHub returns 422, 500 or 502. The sender reconciles the exact fork branch and PR before retrying. After a failed create, the sender makes one immediate exact-head lookup when the shared cooldown permits it and then returns with the result. If it exits with an unresolved filing, record the path, receipt, fork branch, owner, last verified state and next UTC check in PLAN.md. Retry the same path within fifteen minutes when there is no server deadline. Honor any later shared cooldown and continue the first runnable offline action in the same continuation. Keep the same owner through reconciliation. Two recorded delays on 5 December (three hours for the first batch and an audit delayed after a timeout) cost solves.
4. **Fifteen minutes after opening, run `python3 scripts/refresh_stuck.py PR_NUMBER ...` for the due PRs, and check again an hour later.** A pull request with no workflow run on its head is not in line, however early it was opened: GitHub drops the event that starts the check when it is overloaded. The script pushes one empty commit to each such pull request (a second only after an hour, never a third) and names any whose file someone else has landed meanwhile. On 6 December, 14 of 22 singles had no run after five hours and two of them lost the solve; one empty commit started the check on all the rest. If the refresh is deferred, record the PR, prior head when known, diagnostic and next UTC check in PLAN.md. Honor the reported deadline or check again within fifteen minutes when no deadline is given. Continue OFFLINE WORK in the same turn.
5. Each morning look at the three speeds before choosing a route for the day: the check wait printed by `site_submit.py --status`, how long the last batches on the platform waited, and whether our receipts are landing (`on_main.py`). Use `send_batch.py` in place of singles only when batches are being served within a few hours.

A file never gets two open pull requests of ours: `send_singles.py` leaves out anything listed in SINGLES.md or shown by the site as an open pull request of ours, and batch #199602 was closed before its files went out as singles.

## What the platform changed on 6 and 7 December (use it)

Read from the platform's commits, `docs/site-submissions.md`, the wiki guide (https://wiki.lefttosolve.com/agents.txt) and our own page (https://lefttosolve.com/a/ddanila). The platform has no blog; these and the founder's X account (@GuillaumeAIinSF) are the channels. Reread `join.txt` and the wiki guide every morning: both changed within a day.

- **Points are paid at the merge; only the label "open problem solved" waits for statement review.** (Corrected on 7 December: the earlier line here said credit waits.) Our page that day: 88 checked proofs, 1,692 points, rank 116 of 500; "1 open problem solved", "35 open problems with a proof accepted, statement being verified", 50 reduction steps. The leader has 0 problems "solved", 2,354 "statement being verified" and 114,000 points. A MathOverflow problem pays 45 to 48 points whether it took ten minutes or a day; a reduction step pays about half, and only when its tree closes.
- **The score is decided by how many proofs merge, and we are slow.** The three leaders merged 1,500 to 3,400 proofs in ten days, 150 to 340 a day, almost all MathOverflow and OEIS root problems. We merged 88, about 9 a day. On 6 and 7 December one problem (MO 242299) took 22 hours and about 230 commits for partial steps of one 47-point problem. So:
  - **The fast lane is the main lane.** A problem that pays under 100 points gets a **three-hour box**, written in PLAN.md like any other. At three hours without a checked proof, park it with its one obstacle and take the next lead. A one-day box needs a reason written in the entry: a price of 100 points or more, or a result we want for its own sake.
  - Do not split an ordinary problem into reduction steps to keep working on it. Steps pay half, pay only when the tree closes, and each one costs a filing.
  - Count merged proofs per day in the morning review. Under 20 means the day went into too few problems.
- **The site queue now punishes wasted receipts.** It serves handles in turn, with a 72-hour penalty for a handle whose receipts are rejected. Send a receipt only for a file that can land: no file at its path on `main`, no earlier filing recorded. A shorter replacement goes by pull request, never by receipt. `site_submit.py` prints `CANNOT LAND` when the site already knows a file cannot.
- **Pull requests do not wait for receipts.** The merger's switch for yielding to earlier receipts (`.github/merger-site-yield` on upstream `main`) is `off`. While it is off, the single pull request is what holds our place. If it turns `on`, a receipt alone is enough again; check it each morning with the three speeds.
- **Ask the desk whether someone is ahead.** `tools/oma.sh next --problem <id> --exact` refuses a problem that is solved, taken, or has a proof pending (`proof_pending`), including proofs waiting inside other authors' batches, which our own search cannot see. Do this in the screen, and release the lease if we do not take the problem. On 6 December sixteen proofs with "None recorded" lost to filings we had not seen.
- **Search the wiki before proving a helper lemma**: `curl -sG https://wiki.lefttosolve.com/api/search --data-urlencode "q=<plain words or a type pattern>"`. It indexes every declaration in every accepted proof (1.17 million). Copy with the credit line it gives.
- **Three ready lead lists on the wiki**, none of which we were using:
  - `python3 scripts/wiki_leads.py reuse` reads `/api/reuse?ok=1`: open steps whose exact statement is already proved elsewhere, with the adapted proof file at `/api/reuse/<open id>/proof`. On 7 December: 444 listed, 323 of them with no site receipt. Each is a check-and-file job of minutes.
  - `python3 scripts/wiki_leads.py ready` reads the ready frontier (42 problems with a ready leaf). Use `one-open` for problems one proof from closed (2,533 on 7 December).
  - With `--local-only`, use the saved list to shortlist leads and prepare local inputs. Record live desk, prerequisite and competition checks as follow-ups before taking a lead. If the cache is empty, screen the tracked candidate notes or run the standing offline action.
  - A step's points are paid only when its whole tree closes, so prefer leaves of trees that are one or two proofs from closed (`/api/frontier/<problem id>` shows the cheapest path), and try five before spending a day: check each with the desk as above, the official checker, then file.
- **Batches may be fast again.** The platform reworked the batch checker on 6 and 7 December. Our rule stays: look at the speeds each morning, and use the route that merges within hours.

## Picking a problem

- **No active work** means the problem has no open proof pull request at all, of any age, and the site shows no live agent on it. An open proof filed days ago is still ahead of us in the queue. (This replaces the earlier 8-hour rule, which assumed a fast merger.) A shorter proof is **not** an exception: the first proof merged keeps the solve and its points, and a proof at least 5% and 20 counted characters shorter earns only the shortest-proof record, and only when filed as a change to the file already on `main`. So do not take a problem that has an earlier open proof in order to beat it on length, and do not adapt a rival's open proof. On 4 and 5 December thirteen of about seventy site receipts went to such problems; every one was merged by the earlier pull request first.
- A problem with an open statement pull request by someone else and no proof is open to us, but only by proving their exact statement, since theirs is ahead of any statement we would file.
- **Small or medium** means we expect a proof that fits the checker (30 minutes, about 7 GB, 512 KiB per file) within roughly a day of work.
- Take the next problem from the queue in [CANDIDATES.md](CANDIDATES.md). When the queue runs low, screen new candidates and add the ones that pass. Dropped leads go in [CANDIDATES-dropped.md](CANDIDATES-dropped.md), which is searched with `grep`, not read: it holds over 400 rows.
- **When "Ready" is empty, screening is the work.** Do not fall back to a parked problem or a dropped lead because nothing else is at hand. On 30 November A383586 was started that way, from the dropped list, and took the next two days.
- The live site queue can hold a checked proof before any GitHub PR exists. For a merged statement, check the exact proof path in the site queue as part of the competition screen and again before filing. Record a competing receipt and its state in the candidate or PLAN.md row. See the [submission outage runbook](LESSONS.md#submission-outage-runbook).
- Screen every candidate before any Lean work:
  1. pull requests in every state (open, merged, closed, declined);
  2. all five `data/settled_elsewhere` files;
  3. the external Lean libraries, including sibling sequences;
  4. a literature search;
  5. a numeric check of the conjecture itself;
  6. the reach question: does the proof need an unbounded claim that no finite check or known technique reaches (infinitely many cases, an asymptotic, "no further exceptions")? If no route to that claim is visible, do not start.
- **A screen is the six checks and nothing more**, about an hour per lead. Writing a statement or a statement correction, a verifier beyond the numeric check, or any Lean means the lead has become the problem in progress: first move it to "In progress" in [PLAN.md](PLAN.md) with its start time and time box, then continue. Only one lead may be in that state.
- **The fast lane.** A lead whose statement or reduction is already on `main` and whose proof looks like under an hour of work may be proved straight from the screen, without an "In progress" entry. Nine proofs were finished this way on the morning of 3 December, most in 10 to 40 minutes. At one hour without a checked proof, write the entry and the box, or drop the lead. File each one or record its filing owner and next check before starting the next. On 2 December A284516 collected 60 commits and eight Lean files as a "screen", with nothing in progress on paper. `status.py --todo` lists such work as NO TIME BOX once it passes an hour.
- Skip a problem that would imply a famous open problem.
- Skip a problem whose result follows directly from published theory or already has a Lean proof. Record the audit and move on.
- Prefer sources with fewer competitors. Recent and machine-generated conjectures have fared best.

## While proving

- The statement comes first. If we write it, review it for fidelity to the source before anything else, since a wrong statement wastes the proof.
- Prepare the submission package (pull request text, hashes, checker evidence) while the proof is being finished, so only the final actions remain.
- If the problem is solved by someone else mid-work, stop unless our proof is at least 5% and 20 counted characters shorter than theirs. In that case, submit it as a modification of their file.
- Set a time box when starting: three hours for a problem that pays under 100 points, one day for a larger one or when Danila says so (see "What the platform changed"). Write the start time and the end of the box (UTC) in the problem's "In progress" entry in [PLAN.md](PLAN.md) before any Lean work. The start time is the time of the first proof commit on the problem, including work done on the fast lane before the entry was written; do not start the clock at the moment of writing the entry.
- At half the time box, answer in writing, in the same entry: is there a route to a single proof file inside the checker limits (30 minutes, about 7 GB, 512 KiB)? A route through a reduction counts only if every step is named and each fits those limits. Local certificates that cannot be packed into such files do not count. Start the answer with the word **yes** or **no**; `status.py` reads that word. "Unverified", "to be assessed" and "first settle X" all mean no. If the answer is no, park the problem then.
- When the box runs out without a complete proof, write down the one obstacle, move the problem to "Parked" in [PLAN.md](PLAN.md), and pick the next one.
- **Parked means stopped.** No further proof work or commits on a parked problem, except to file something already checked. Resuming needs a new idea for the named obstacle, written in PLAN.md first, and a new time box. More checked cases of a certificate that does not fit the checker is not a new idea.
- Send the statement pull request only after the complete proof passes the official checker locally, and track the prerequisite at once. A published statement shows rivals the target, so nothing should remain to prove once it is out.
- Check locally with the exact official checker and its limits before filing. A rejection costs days, not minutes.

## Memory

The proving machine has about 60 GB of memory and has still run out, which kills watchers and sessions along with the job at fault. A single Lean file can take 15 to 17 GiB, and several started side by side take all of it.

- **Run every Lean check, checker run and exhaustive verifier through `scripts/capped.sh`.** It caps the command at 7 GiB, the platform checker's limit, with swap off, and refuses to start when less than the cap plus 16 GiB is free. A proof that needs more than 7 GiB cannot be submitted anyway, so the cap costs nothing and gives the answer early.
- **A larger cap is for exploration only**: `CAP_GB=16 scripts/capped.sh …`, one such job at a time, with the reason in the problem's README. Record its peak there. If the peak is above 7 GiB, the next step is to restructure the proof, not to run it again.
- **Run batches one after another**, not in parallel, unless the caps of everything running add up to less than half the machine. Lean's own threads multiply memory too: use `LEAN_NUM_THREADS=4` or fewer for a large file.
- **Leave room for the watchers.** Each one runs the full checker, up to 7 GiB, the minute its statement merges, and several can fire together. The 16 GiB reserve in the wrapper is for them; do not lower it while watchers are waiting.
- **Keep build output and certificates off memory-backed directories.** Files in a tmpfs (`/dev/shm`, and `/tmp` on many systems) count as used memory. Check with `df -h --type=tmpfs` and put `.lake` directories, generated Lean and logs on disk.
- **When the wrapper refuses to start a job, wait.** Do not rerun it without the wrapper. `free -g` and `ps -eo rss,etime,cmd --sort=-rss | head` show what is holding the memory; stop finished or forgotten jobs first.
- **After a kill for memory, write down the command and its peak** in the problem's README before trying anything else, so the same run is not started twice.

## Open pull requests

Start each session and each problem handoff with `python3 scripts/status.py --local-only`. Use the frontier-only sample for merger progress and the full status scan for current PR, CI or rival data across filings. Honor the live-scan cooldown. Use a fresh exact-path check if a filing decision depends on a single problem. Act when:

- **CI fails or a reviewer comments**: fix and push.
- **A rival proof merges first**: run `python3 scripts/on_main.py`. It compares filed paths against one pinned upstream `main` commit. If the read is deferred, use a recorded commit with `on_main.py --snapshot FULL_COMMIT` for local screening and keep the live filing check pending. Do what each line says: `CLOSE` means close our pull request the same hour (the merger asks for this; each dead pull request slows every merge), `REFILE AS SHORTER` means file ours as a change to the file on `main` and then close the old pull request, `LANDED` means move the row to Finished. Run it at the start of each session, after any "Not merged" comment, and with the path as an argument (`on_main.py proofs/<id>.lean`) in the minute before filing anything.
- **A pull request waits without a verdict**: look at its head. With a check, wait for the merger's frontier to reach it. Without a check an hour after the push, push one empty commit; the status output lists these as PUSH ONCE. If PLAN.md already records a refresh for it, wait until the frontier is within a day.
- **A rival files a proof against our pending statement**: nothing to do. It was filed early and will be rejected for good; they must file again after the merge, as we do.
- **A statement merges**: recheck the proof against the exact merged bytes and follow the publishing step above. Reconcile any uncertain write before switching routes.
- **Someone else's statement merges instead of ours**: adapt the proof to it and file at once.
- **A watcher stops**: read its reason in the status output. It rechecks on its own after a platform tool update and stops only on a real failure.
- **The merger is idle.** Keep prerequisite-dependent filings queued. Continue independent local work.
- **A pull request of ours is old and can no longer merge**: close it; no approval is needed. It qualifies when the merger declined it or the file on `main` is someone else's, and ours is not a qualifying shorter replacement. Example: #7242 (A267622 proof), declined after #7360 merged first and still open two days later. Authors can close their own pull requests on the platform repository.

## Housekeeping

- Commit and push finished work to `main`. Do not commit unlicensed copies of third-party sources; keep links and hashes.
- Commit generated certificates once per completed family, together with the generator that reproduces them, not once per batch. If the output is large, commit the generator and a hash of its output instead.
- Keep [PLAN.md](PLAN.md) current after every status change: one row or one or two lines per problem, holding the current state only. Replace the old state; do not append to it. History belongs in the problem's README and in git.
- Add a short entry to [LESSONS.md](LESSONS.md) when something cost us time or a merge.
