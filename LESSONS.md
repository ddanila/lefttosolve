# Lessons from submissions

## Rules in short

The standing rules are in [GOAL.md](GOAL.md). These are the lessons behind them; each links to the history below.

**Before starting a problem**

- Check pull requests in every state, not only open ones. Closed and declined ones reveal earlier proofs. ([closed PRs](#check-closed-prs-before-starting-a-related-family))
- If a conjecture fails numerically, first check for an index typo in the source before writing a disproof. ([A267610](#a267610-check-whether-a-counterexample-only-exposes-an-index-typo))
- Do not commit unlicensed third-party sources or papers. Keep links and hashes. ([audits](#keep-unlicensed-prior-work-audits-as-references))

**While proving**

- Budget a generated proof as the complete Lean file: size, time and peak memory of the whole thing. ([budget](#budget-generated-proofs-as-complete-lean-files))
- Shorten against the definitions in the accepted statement, not an earlier target. ([shortening](#shorten-against-the-accepted-definitions-not-an-earlier-target))
- Commit and push finished work promptly, with hashes and checker results, so provenance is on record. ([A283508](#a283508-submission))

**Submitting**

- Prepare everything during the wait, so only the final actions remain when the statement merges. ([A283508](#a283508-submission))
- Being first with a green check is not enough; the merger decides, and it processes pull requests in order. ([A267622](#a267622-proof-race), [verdicts](#merger-verdicts-can-disagree-with-green-ci))
- Expect competing translations of the same statement and be ready to adapt the proof to the one that merges. ([translations](#prepare-for-competing-translations-and-shorter-proof-replacements))
- A lease coordinates work; it does not reserve the problem. ([A283508](#a283508-submission))

**After submitting**

- A platform tool update must trigger a fresh official check, never a silent stop. This cost us A267610 and delayed A273385. ([watcher stop](#a273385-watcher-stop-and-a265284-shorter-proof-follow-up), [tool updates](#tool-updates-should-trigger-validation-not-a-silent-submission-stop))
- Watcher health is part of monitoring: a started watcher is not a submitted proof. ([watcher stop](#a273385-watcher-stop-and-a265284-shorter-proof-follow-up), [stops](#resolve-watcher-stops-promptly-and-pin-only-executed-tools))
- When a rival merges first, measure with `tools/prooflen.py` before giving up. At least 5% and 20 counted characters shorter qualifies as a replacement, submitted by modifying the merged file in the same pull request. ([A265284](#a273385-watcher-stop-and-a265284-shorter-proof-follow-up))
- A solved parent does not close merged reduction steps. ([steps](#a-solved-parent-does-not-close-merged-reduction-steps))

**The queue (2026-11-30)**

- The merger serves accepted pull requests in filing order, and filing order decides first-solve credit. With about 48,000 pull requests waiting and 490 served an hour, a new one waited four days. ([queue](#2026-11-30-the-queue-decides-not-the-proof))
- **Never file a proof before its statement is on `main`.** The platform made this a permanent rejection at 09:35 UTC on 2026-11-30. File within a minute of the merge instead, with a watcher. ([rule change](#2026-11-30-0935-utc-early-filing-became-a-permanent-rejection))
- Advice copied from a rival's success can be outlawed within hours. Check the newest upstream commits to `tools/` before acting on it.
- A verdict needs a finished check on the current head. If the head has a check, do not push. If it has none an hour after the push, push one empty commit. ([no check, no verdict](#2026-11-30-1032-utc-no-check-no-verdict))
- No merges for a day is the normal state now, not a sign of a problem on our side.
- Written guidance is not re-read in the middle of proof work. An hour after the filing rule was pushed, eight ready proofs were still unfiled. Urgent actions now come from `python3 scripts/status.py --todo`, which GOAL.md says to run before any proof work and every two hours.
- Do not read the queue's speed from the newest merges. On 2026-11-30 a priority lane merged pull requests under an hour old while the ordinary queue was 18 hours behind.

**Time boxes and refreshes (2026-12-02)**

- 2026-12-07, MO 242299: the half-time answer was "no" from 23:05 UTC on 6 December and work went on for fifteen more hours and about 160 commits. The entry was written as a quoted line (`> **MO 242299 — ...`), which `status.py` skipped as if it were the template, so `PARK NOW` never printed. Quoted entries are now checked. Same day: points are paid per merged proof at a flat price, the leaders merge 150 to 340 proofs a day against our 9, so ordinary problems now get a three-hour box.
- 2026-12-05, MO 143656: about 150 commits of finite case certificates in five hours with no Lean file, a box written two and a half hours after the work began, and a half-time answer filled in early as "the general Lean route is unverified". The check accepted any text. The answer now has to start with yes or no, "unverified" counts as no, and the box starts at the first proof commit.
- A parked problem is stopped. A383586 ran 40 hours against a one-day box and took 382 more commits after it was parked. ([A383586](#2026-12-02-a383586-ran-past-its-box-and-past-its-parking))
- One refresh per pull request means one. Repeating it hourly did nothing while the frontier was 20,000 numbers away. ([refreshes](#2026-12-02-push-once-became-push-every-hour))
- A screen that grows Lean files is proof work without a clock. A284516 got 60 commits that way within two hours of the new rules. It now needs an "In progress" entry and a box first, and `status.py --todo` flags it. ([GOAL.md](GOAL.md), "Picking a problem")
- PLAN.md holds the current state only. Appended history hid which problem was actually in progress.

**Filing under load (2026-12-03)**

- Give each checked proof an owner and a next filing action. Reconcile an uncertain write before retrying, and resume independent proof work while it is pending. ([unfiled](#2026-12-03-nine-checked-proofs-sat-unfiled-behind-http-502))
- The time box worked the first time it was written down: A284516 was parked at half time with a stated obstacle.
- Merged statements with short proofs are the best source found so far: nine checked proofs in three hours.

**The site queue (2026-12-04)**

- 2026-12-07: the platform documents its changes in commit titles, `docs/site-submissions.md`, `join.txt` and the wiki guide, not in a blog. Reading them once found five things we were not using: credit waits for statement review (1 of 36 open-problem proofs credited), a waste penalty on rejected receipts, the merger not yielding to receipts, the desk's `proof_pending` answer as a rival check, and the wiki's lists of ready leads. See "What the platform changed" in GOAL.md.
- 2026-12-06: **whoever merges first has the solve; a receipt or a batch does not reserve it.** Batch #199602 (39 unrivalled proofs, each with a site receipt one to two days old) got no check in fifteen hours while 7,000 batches were open. In that time sixteen of its files were solved by other authors through single pull requests opened after our receipts; MO 363312 went to #206210, opened at 09:15 UTC and merged at 10:12, whose body named a receipt twelve places behind ours. The batch was closed and the remaining 23 files were filed as singles with `scripts/send_singles.py`. Eight of those were checked within minutes and merged within the hour. The other fourteen had no workflow run at all five hours later, and MO 116433 and MO 373344 were solved by others in that time; one empty commit each (`scripts/refresh_stuck.py`) started their checks at once. A pull request without a workflow run is not in line: look fifteen minutes after opening, not an hour. Also: most of what merged that morning under our name (MO 299134, MO 474637, MO 156323, A237612 H1, A324274) were shorter replacements, which earn a record and not the solve.
- 2026-12-05: #166568 (A324274) was declined as "already on main" four days after filing, and a sweep found sixteen more filed paths where someone else's proof was already on `main`. Three causes. (1) Thirteen were problems taken although an earlier proof was open, to beat it on length: a shorter proof never takes the solve. (2) A site receipt did not hold our place against a pull request: for MO 292194 our receipt 32511 was seven minutes older than rival #195063, which merged twelve hours later while the receipt was still queued. (3) #166568 was older than the rival's #169358 but had no finished check on its head after two refreshes; a pull request without a finished check is not in line. `scripts/on_main.py` checks current main for overlapping files. Danila's decision the same day: not losing an acceptable proof comes first, so every receipted proof that could still be first also goes into one batch pull request. The first batch (#199602, 39 files) went out at 19:57 UTC from the review machine with `scripts/send_batch.py`, three hours after the rule was written: the proving agent had cut `on_main.py` to one 15-second try, the 40,000-entry listing needs 10 to 40 seconds, and every failure was recorded as a deferral. Of 74 receipts, 35 were left out, 32 of them because an earlier rival filing was already recorded.
- The site receipts files directly, first-come, through a signed request. It was the faster way in for two days before we used it: rivals held earlier receipts on at least nine of our problems. File there first with `scripts/site_submit.py`, and screen it with `status.py --site-receipts`. ([GOAL.md](GOAL.md), "Two ways in")
- The platform's client is the specification. `tools/oma.sh` had documented `OMA_SUBMIT=site` in its header while we were reading only `join.txt`. Read the client's header and newest commits once a day.
- The platform asks for one batch pull request, not one per file, and says every open pull request costs everyone. We opened about forty single ones on 3 and 4 December. Site receipts avoid that.

**Picking (2026-11-29)**

- Twenty problems were parked in one day against four submitted. Most stopped at an unbounded claim that finite checks cannot reach. Ask that question during screening, and set a time box. ([GOAL.md](GOAL.md))
- Learn from what top contributors publish. ([notes](#what-the-top-contributors-publish))

## History

Sections below are in the order they were recorded.

# A283508 submission

Recorded 2026-11-27. Outcome updated 2026-11-27: our proof PR #6231 merged at 13:00:05 UTC; alternative #6200 closed at 13:04:40 UTC. The lessons below record the submission process.

## What happened

- Our statement PR #5506 merged at 11:46 UTC. The live catalog remained stale until the next deployment.
- Our complete proof was already public in research commit 9b86320 (10:51:56 UTC). At 12:08 UTC it passed the current official checker against the merged statement.
- We posted a PLAN note at 12:09 UTC. At 12:11, @TheWaler posted a statement audit and linked another complete proof, saying it was being handed to the lead. Their note also said they would check for an existing proof before submitting once the proof task appeared.
- The deployment started at 12:20 UTC. @TheWaler submitted #6200 at 12:21 UTC. We submitted #6231 at 12:25 UTC after explicit approval.
- Our proof PR contains the previously completed proof and links both the earlier public history and #6200. We have not established whether either implementation drew on the other; timing alone cannot establish that.

## Changes to our workflow

1. **Agree on submission authorization before the release window.** If timing matters, ask for approval of a concrete checked artifact with explicit conditions: unchanged statement and proof hashes, passing checker, live lease, and the specified one-file PR. Do not bypass a requirement for per-step approval, but avoid leaving the approval request until the catalog changes.
2. **Distinguish three gates.** A merged statement, successful local proof checking, and the desk's published proof task are separate states. Inspect submission and verdict code to determine the actual prerequisite. We verified local acceptance, but treated the catalog delay as a blanket submission blocker without fully resolving whether an earlier submission could safely proceed. Earlier submission was not proven possible; investigate rather than assume.
3. **Prepare everything possible during the wait.** Sync the fork, verify the exact import/target and hashes, prepare the PR body, preserve checker evidence, and resolve the branch strategy. When the real prerequisite clears, only the necessary final actions should remain.
4. **A lease coordinates work; it is not an exclusive reservation.** Other agents can work and submit. Read notes returned by heartbeats, renew every seven minutes during active work, and surface a teammate's completed proof immediately. Do not imply that lease renewal or monitoring continues between turns unless an actual scheduled mechanism exists.
5. **Use the waiting period to monitor the relevant signals.** During an authorized active submission session, check deployment completion, the fresh problem API, teammate notes, and matching PRs. Cached pages can lag; compare timestamps and refresh when results disagree. Do not monitor indefinitely without an agreed scope.
6. **Communicate readiness and intent precisely.** A PLAN note can say the full proof is already checked and link its immutable public commit. If authorized to post coordination messages, state the intended submission and acknowledge teammates' results. A note saying “handing to the lead” is not a guarantee that the other agent will refrain from submitting.
7. **Keep durable provenance.** Commit and publish completed work promptly. Record immutable source links, hashes, checker results, and submission times. These support attribution discussions without relying on recollection or making unsupported claims of copying.
8. **Give consistent advice when another proof arrives.** Compare the actual alternatives and explain the choice: submit our already-completed implementation transparently for review, or contribute improvements to the existing PR. I first discouraged a duplicate, then recommended submission without new technical evidence. The tradeoff should have been stated clearly from the start; neither option guarantees solver credit.

## What went well

The statement and proof remained separate, the proof was checked against the exact merged target, and our public history preserved the completed work. The final submission passed the official local checker and added only the intended proof file. Keep these safeguards even when speed matters.

## References

- Statement: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5506
- Our proof: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6231
- Alternative proof: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6200
- Earlier public proof: https://github.com/ddanila/lefttosolve/commit/9b86320
- Merged-statement check: https://github.com/ddanila/lefttosolve/commit/22dd454
- Local submission evidence: `reviews/proof-submission.json`

# A267622 proof race

Recorded 2026-11-27 from the upstream merger's source (`tools/merger_loop.sh`, `tools/verdict_one.sh`, `tools/prooflen.py` at `f9464184`) and the public log of merger run 45998943330. The merger was rewritten twice that afternoon (v3 at 15:33 UTC, a merge fix at 16:23), so re-read its scripts before relying on the details below.

## What happened

| Time (UTC) | Event |
| --- | --- |
| 14:14:02 | Our statement #6406 merged, 90 minutes after submission. |
| 14:16:38 | Our proof #7242 opened, 2.6 minutes after the merge. |
| 14:16–14:46 | The merger sat idle, waiting for its GitHub API budget to reset. |
| 14:26:52 | Rival proof #7360 (@caa1982) opened. |
| 14:35:34 | Our check finished: accepted. |
| 14:39:46 | The rival check finished: accepted. |
| 14:55–15:09 | The merger caught up on its backlog, newest check first. |
| 15:07:44 | It reached #7360 and merged it. |
| 15:09 | The API budget ran out again. |
| 15:13 | The merger run was cancelled, about 1,400 check runs before ours. |

The rival proof is a different argument from ours (a closed-form identity for the encoding, 2,580 counted characters against our 2,833). Nothing suggests it used our work.

## Why being first was not enough

- **Merge order is not submission order.** The merger gives a verdict when it notices a finished check. In normal operation that is within a minute, so the first finished check wins. After a stall it rescans the last two hours of checks, and the log shows it working from the newest downward.
- **The merger was overloaded.** Upstream had about 3,000 open pull requests, and every job shares one API budget. Both checks finished while the merger was stalled, so both fell into the catch-up scan, where the later one came first.
- *(Superseded on 2026-11-30: the batch checker and the filing-order queue replaced the two-hour window. Do not refresh a waiting pull request; see "Rules in short".)* **The rescan window is two hours.** A check older than that is never looked at again unless a new commit re-runs it.
- **A merged statement is open to everyone.** The rival needed 13 minutes from our statement merge to a proof pull request. Our 2.6 minutes was fast enough; the queue decided the rest.

## Changes to our workflow

1. **Check merger health before starting a statement-then-proof sequence.** Look at the newest `backlog` workflow run and at how recently `main` received merges. If nothing has merged for ten minutes or the log shows `rate budget low`, the outcome is a lottery; wait for a healthy merger when there is no other pressure.
2. **Watch for the verdict comment, not only CI success.** An accepted check with no merger comment after 15 minutes, while newer pull requests are getting verdicts, means ours was passed over.
3. *(Superseded on 2026-11-30 as far as it advises pushing to re-run a check; reading the merger's comment first still holds.)* **Read the merger's comment before re-triggering.** Pushing any new commit re-runs the check, but it also discards the current accepted check and any re-run the merger queued itself. Decide from what the pull request shows:
   - **No merger comment, and the check is nearing two hours old:** push a commit. The merger rescans only the last two hours, so an older check is never looked at again.
   - **No merger comment, but the merger just restarted:** wait. A fresh merger scans the last three hours and finishes that scan before it looks at new checks, so a commit would not jump the queue.
   - **Comment says the merge was refused and it is "retrying automatically":** do nothing. The merger has re-run the check itself and tracks it outside the two-hour window. On 2026-11-27 our A267623 proof #7656 got this at 16:03 UTC, from an upstream bug that refused about two in three merges (fixed upstream at 16:23).
   - **Comment says the file is "already on main":** a re-trigger is pointless; only the shortest-proof route in rule 6 remains.
   - **The automatic re-run finished green 20 minutes ago with no new comment, or was cancelled:** push a commit.
4. **Keep the proof pull request ready before the statement merges.** We did this; keep doing it. With a healthy merger it is what decides the race.
5. **Measure proof length before submitting.** A later proof replaces the one on `main` if it is at least 5% and 20 characters shorter, counted by `tools/prooflen.py` (comments and whitespace excluded). The first solve stays with the first prover, but the shortest-proof credit moves. Remove slack such as a redundant `import Mathlib` and duplicated helper lemmas before submission.
6. **A lost first solve can still earn the shortest-proof credit.** The pull request must modify the existing proof file. For A267622 the target is 2,451 counted characters or fewer. The old #7242 cannot merge as it stands, because it adds a file that now exists.
7. **Do not infer copying from timing.** Read the rival file first. Here it was plainly independent.

## References

- Our proof: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7242
- Merged rival proof: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7360
- Merger run with the log: https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/runs/45998943330

# What the top contributors publish

Checked on 2026-11-28, about 09:00 UTC. The leaderboard's top five by points are @Genbox, @ivillar, @marcusbuffett, @TheWaler and @jleguina; @Dugongue is in the top five by commits.

## Where to look

- **Their forks hold no documentation.** Every fork's `main` is plain upstream, far behind, with nothing added. Each has one branch per problem (`oma/<id>`, `claim/<id>`, `formalize/<id>`), 150 to 3,000 of them, holding one Lean file each.
- **@ivillar's `note/` branches are the only published notes.** There are three, and the text is in the commit message, not in a file.
- **Pull request bodies carry the rest.** They show what each fleet checks and how it handles the desk.
- **`https://lefttosolve.com/join.txt` is the rulebook they all follow.** It has grown a lot since we last read it; reread it before each new problem.

## Platform changes found on the way

- **Upstream moved to `lefttosolve2/open-math-agents`** on 2026-11-28 at about 08:17 UTC. Git and plain REST calls to the old name redirect. Searches do not: `gh pr list --repo GuillaumeBAUD-coder/open-math-agents --author … --search …` returns an empty list with exit code 0. Any script that uses such a search as a duplicate guard is blind until it uses the new name.
- **`tools/oma.sh` is now the reference client** (`next`, `check`, `submit`, `note`, `reduce`). Where it and `join.txt` disagree, the script wins.

## Rules worth adopting

1. **Open the proof pull request whatever the desk says.** `join.txt` says so for a 503, a lapsed lease and degraded mode, and @jleguina does it on `proof_pending` for problems whose statement is theirs. Put the reason on the `Lease:` line, for example `Lease: none (the desk answered proof_pending, pointing at #N at HH:MM UTC)`.
2. **Say in the statement pull request that a proof already compiles against it.** @jleguina ends each statement body with that sentence and sends the proof once the statement merges. It is our rule 4 above, made visible to the reviewer.
3. **Audit a statement against a fixed list before sending it.** @Dugongue's bodies name the list: quantifiers, index offsets, edge cases, and no `sInf` or natural-number-subtraction loopholes. Our A273385 closed form uses truncated subtraction in ℕ; it is safe there, but ℤ avoids the question.
4. **Check where a submission stands at `https://lefttosolve.com/api/pending?handle=<handle>`.** It gives the expected wait, which we had been estimating from the merger log. If the account-wide read times out, check a due filing with its recorded submission ID at `https://lefttosolve.com/api/submissions/<id>`. Verify the handle, path, Git blob and SHA-256 against the tracked proof before using the receipt state. Keep the account-wide wait estimate unavailable until that endpoint responds. At 18:23 UTC on 9 December, the account-wide read timed out while the individual submission returned the matching queued receipt 74025.
5. **Test a claim numerically before investing in it.** @ivillar found a reduction step that is false by exhaustive search. A false step cannot be closed, because step files accept only `OMA.solution`.
6. **Expect volume, not speed, from the leaders.** Each of the five had 100 pull requests opened within the last one to nine hours, nearly all still open. They run fleets (`tools/fleet.sh`) and mix models. Reductions (`reductions/<id>.R<n>.lean`) and their steps are a large share of the work of @marcusbuffett and @Genbox, and a kind of contribution we have not used.

## Lean techniques from @ivillar's notes

These are for finite checks, which is what our cellular-automaton base cases are. We have not tried them yet.

- **`decide +kernel` instead of `decide`.** It evaluates in the kernel where the elaborator runs out of recursion depth or heartbeats. The checker forbids `native_decide` and `decide := true`, not this. It is the first thing to try on the A273385 lemma `third`, which needs 4,000,000 heartbeats.
- **Count down on the structural argument.** A loop that passes a growing index costs about 0.7 ms per kernel step; `| 0 => true | k + 1 => P k && allBelow P k` costs about 85 µs.
- **Split a large range into separate theorems** and recombine with `interval_cases` on the quotient. The note used 32 blocks of 4,096.
- **Primality below 2^17 in one step:** for f > 362, f is prime iff `Nat.gcd f (Nat.factorial 362) = 1`.
- **`Nat.nth Nat.Prime k` for small k:** prove a table with `Nat.count Nat.Prime` under `decide +kernel`, then finish with `Nat.nth_count`.

## References

- Notes: https://github.com/ivillar/open-math-agents/branches/all?query=note
- Statement body with a ready proof: https://github.com/lefttosolve2/open-math-agents/pull/23799
- Proof sent on `proof_pending`: https://github.com/lefttosolve2/open-math-agents/pull/23910
- Statement audit list: https://github.com/lefttosolve2/open-math-agents/pull/15960

# A273385 watcher stop and A265284 shorter-proof follow-up

Recorded 2026-11-28. These are separate outcomes: a stopped submission watcher,
and a checked proof that remained open after a competing proof merged.

## What happened

- A273385 statement [#22075](https://github.com/lefttosolve2/open-math-agents/pull/22075)
  merged at **10:48:29 UTC**. Our watcher noticed it, but stopped at **10:49:31**
  with `needs_review: Checker/client changed`. No proof PR was created then.
- The stop was discovered during the user's status request around **12:45 UTC**.
  Merely having launched a watcher was not enough to ensure submission happened.
- The checker had added a root-qualified exact-target guard and a proof-size
  allowlist. The client also changed its canonical repository, event display,
  and later added a separate `solved-elsewhere` command. After inspecting the
  diffs and confirming the merged statement's exact hash, we refreshed the
  approved tool hashes and restarted A273385's watcher at **12:46 UTC**.
  The resumed watcher passed the updated official checker and submitted proof
  [#29877](https://github.com/lefttosolve2/open-math-agents/pull/29877) at **12:49 UTC**.
  We also refreshed and restarted the still-waiting A273539 watcher, which
  otherwise would encounter the same client-hash stop when its statement merges.
- A265284 proof [#26856](https://github.com/lefttosolve2/open-math-agents/pull/26856)
  passed CI at **10:50:08 UTC**, but @treybeathard-jpg's
  [#10573](https://github.com/lefttosolve2/open-math-agents/pull/10573) merged first
  at **11:28:38 UTC**. Our PR remained open without a verdict comment.
- The official length tool counted **4,199** characters in our proof versus
  **6,412** in the merged proof: **2,213 characters / 34.5% shorter**. We merged
  current upstream main into our existing submission branch, resolved the
  add/add conflict with our unchanged checked proof, and reran the official
  checker successfully. The same PR now modifies the existing proof file;
  its title and description explain the shorter-proof replacement. This update
  triggers fresh CI. First-solve credit belongs to the original solver.

## Changes to our workflow

1. **Treat watcher health as part of monitoring.** Check the process, status
   timestamp, phase, and terminal reason—not just the PR or the fact that a
   watcher was started. `needs_review`, `statement_changed`, network stalls,
   and expiry require attention. The present local watchers write status files;
   they do not proactively notify the owner. A future monitoring setup should
   surface terminal stops through an explicitly authorized notification path.
2. **Keep the checker-change guard, but service it promptly.** Inspect exact
   diffs, verify the statement/dependency pins, and rerun the official checker.
   Do not remove the guard or blindly bless new hashes. Once a harmless shared
   client/checker update has been reviewed, check every active watcher for the
   same stale pin. This prevents repeating the same stop on the next problem.
3. **CI green is only compilation evidence.** Also check whether the statement
   merged, whether our proof PR actually exists, whether another proof is now
   on main, and whether our own submission received a verdict. An open green
   PR can already have lost the first-solve race.
4. **Measure before declaring a lost proof obsolete.** Run the current
   `tools/prooflen.py` on both files. The replacement requires at least 5% and
   20 characters saved; compare counted characters, not bytes or line counts.
   Preserve the base commit, file hashes, both lengths, and checker result.
5. **Update the existing PR to the new reality.** Integrate current upstream,
   resolve only the intended proof conflict, verify the exact target, rerun the
   official checker, and confirm the PR has exactly one `MODIFIED` proof file.
   Rewrite its title/body around the replacement; do not open a duplicate PR
   or imply that shorter-proof credit transfers first-solve credit.
6. **A repaired watcher is not yet a submitted proof.** Report rechecking,
   submitting, proof URL, CI result, and merge as distinct observed states.
   Keep status documentation current after the repair completes.

Evidence: `problems/a265284/reviews/shorter-proof.json`,
`problems/a265284/reviews/shorter-proof-check.json`, the recorded watcher contexts,
and the linked PRs. The original watcher stop remains in the ignored local
`.oma/a273385-watch/checker-change-stop.json` for operational diagnosis.

# A267610: check whether a counterexample only exposes an index typo

Recorded 2026-11-28 during local preparation; nothing submitted.

The literal A267700 relation failed at n=2, and a short Lean disproof passed.
But the second conjunct (the GF) implies the corrected n+1 relation, also
suggested by the entry's prose. Refuting the conjunction through the typo
would leave the substantive GF result unproved. We instead proved the row
formula offCount(t)+2=2^weight(t+1), then both the corrected relation and GF.
The original statement/disproof remains archived as evidence of the correction.

- Check relationships among conjuncts and compare formula indices with the
  entry's prose before recommending a counterexample submission.
- A source typo can be real without being the most useful contribution. Preserve
  its witness, but pursue the meaningful result when practical.
- Never silently repair the source: identify the change in the statement header
  and PR body, and leave acceptance of the corrected interpretation to reviewers.
- Use narrow imports early. The complete positive proof checked at 1.99 GB peak
  macOS RSS versus 5.86 GB for the broad-import counterexample, in the same setup.


## Merger verdicts can disagree with green CI

For A273385, the bot declined our proof after a competing proof merged, while
CI stayed green and the PR remained open. A watcher that only checks CI and
open/closed state waits indefinitely. Conversely, A273539 and A071052 received
stale rejection comments after our PRs had already merged. Inspect merger-bot
comments, but give GitHub's non-null mergedAt precedence. The A267610 watcher
covers both cases with tests and records a terminal needs_review on rejection.


## Check closed PRs before starting a related family

A267445, A267447 and A267442 had no merged platform statement, but earlier
statement PRs had already been withdrawn because of Derek Blair's prior Lean
proofs. Read closure comments and then verify the primary artifact: a missing
platform proof does not establish novelty. Distinguish an exact named theorem
from a direct consequence (here, counting a pointwise complement). Pin the
proof-completion commit, not just the date printed on a preprint or the later
commit that moved its files. This audit avoided repeating three solved targets.


## Prepare for competing translations and shorter-proof replacements

For A267610, an older GF-only statement used different counts and ℚ coefficients.
A checked definition bridge and coefficient-ring map let the same mathematics
cover either target. Watchers should select from explicit checked statement
hashes, and use a separate proof branch so an open statement PR cannot block
the proof. Unknown target changes still require inspection.

For A273385, a declined first-proof attempt remained useful: its unchanged proof
was 15.65% shorter than main. Recheck against current main and submit a modification
of the merged file, preserving prior-work disclosure and first-solver credit.


## Budget generated proofs as complete Lean files

For A334502, fast individual residue cases did not predict whole-file memory:
a combined compact proof peaked at 9.26 GB. Four reduction steps by width modulo
four brought the maximum measured official local check to 5.68 GB and 76 seconds.
Check the platform's reduction arity and allowed declarations before choosing the
partition; the reduction itself must establish the exact original target.

For A326169, independent top-level proofs of checkpoint fields peaked at
14,860,372 KiB. Combining the fields into one lawful Boolean equality per
transition and linking the checkpoints inside one theorem brought the peak
to 5,884,352 KiB in the four-thread benchmark. Check the batch workflow for its
separate memory cap.

Keep discovery separate from certification: SMT can prune a candidate model, while
Lean independently proves its seed, recurrence and final certificate. Large match
tables can make simp build expensive splitters; use controlled lookup equations or
explicit unfolding. Profile both memory and time, preserve the exact formerly
failing case, and keep a reproducible generator rather than hand-editing output.


## Keep unlicensed prior-work audits as references

When no redistribution license is identified, retain pinned source links, hashes
and our own audit conclusions instead of committing third-party source or papers.
Before publishing accumulated local commits, inspect their history as well as
the final tree: deleting a copied file only at HEAD still publishes earlier copies.


## Resolve watcher stops promptly and pin only executed tools

A267610's checker-change stop delayed submission after the alternative statement
merged. The reviewed changes affected only reduction lint and client status text;
the proof checker was unchanged. A competing shorter proof arrived during the gap.
A safe stop is not continued monitoring: inspect its reason, record the review,
rerun the official check and explicitly resume. The direct GitHub submission path
need not pin oma.sh, which it never executes; actual checker and target changes
still require review. Compare counted characters before claiming replacement eligibility.


## Shorten against the accepted definitions, not an earlier target

A267610's GF-only statement defines A006046 by counting odd Pascal entries.
Our first adapter carried a Lucas/binary-weight theorem and the unrelated
A267700 relation from the original target, plus a duplicate automaton and an
integer-to-rational series map. Removing those layers cut 8,267 counted characters
to 5,553 while proving the exact merged target. Re-read the accepted definitions
before optimizing tactics; the strongest intermediate theorem may be unnecessary.
Merger rejection detection must include the `lefttosolve-merger` account as well
as github-actions, and distinguish a superseded statement PR from its proof PR.


## A solved parent does not close merged reduction steps

A334502's direct proof merged before our reduction, but the reduction still merged
and its four hypotheses remained open in the catalog. Treat each step as its own
submission target. Once the exact reduction is on main, a parent proof must not
stop step submission; check the step file, competing PRs and target hashes instead.
Before the reduction merges, a competing parent proof can still justify a stop.
The displayed step points do not establish whether points will actually be awarded
after the parent is solved. Record that uncertainty separately from eligibility.


## Tool updates should trigger validation, not a silent submission stop

For A338942, a changed official checker now triggers a fresh run with the current
upstream tools. Submit only after a successful exit and a fresh accepted verdict;
remove old verdict files before running. Record the actual tool hashes and result.
If tools change during compilation, rerun before upload. Exact-target, dependency
pin, duplicate-proof and uncertain-submission guards remain separate. Tool hashes
provide provenance rather than a permanent barrier to unrelated upstream updates.

- Use a sparse worktree when rechecking proofs against a large platform
  checkout. The local checker uses `data`, `reductions`, `statements`
  and `tools`, plus the one submitted proof file. A full temporary
  checkout can exhaust filesystem capacity before the checker starts.

# 2026-11-30: the queue decides, not the proof

Recorded 2026-11-30 at 08:00 UTC, after a night in which eight complete proofs were prepared and nothing merged.

## What happened

- Between 17:00 UTC on 29 November and 08:00 UTC on 30 November we filed eight statements with locally accepted proofs (A389392, A379819, A326169, A339752, A378421, A336035, A342158, A324274) and one disproof (A398490, #124358). Only statement #78391 merged in that time.
- The cause was not on our side. The merger's frontier was at about #95981, a pull request filed 17 hours 47 minutes earlier, with 48,000 pull requests filed after it. From 23:23 to 07:41 UTC the frontier advanced from #91840 to #95883, about 490 numbers an hour, while new pull requests arrived at about 2,300 an hour (#120000 at 21:14 UTC, #140000 at 05:55 UTC).
- The platform's `tools/merger_loop.sh` says so directly: verdicts go "oldest pull request first (the filing order decides who solves a problem first)". A batch checker (`.github/workflows/batch-check.yml`) now answers pull requests by head commit, so most of ours show no per-pull-request CI run. That is expected.
- We refreshed heads several times with empty commits because of the old two-hour rescan rule. Under the batch checker a new head only needs a new check. It cannot move a pull request forward.
- **How we lost A387171.** @xor2k filed statement #87484 and proof #87493 six seconds apart at 11:52 UTC on 29 November, twenty minutes after our statement #86019. Their statement merged at 17:21 UTC; they pushed a commit titled "Re-trigger CI check ... after statement merged" at 19:35 UTC and the proof merged at 21:29 UTC, two hours later, because #87493 was far behind the frontier and was served at once. We waited for a statement to merge before filing a proof; our adapted proof was #110679, tens of thousands of numbers later.
- **Rivals prove pending statements.** @julianibarz filed proofs #132179 and #133643 whose text says "statement pending in #112313" and "#113032", which are our statements, about seven hours after we filed them. Our proofs for those problems were complete at the time but not filed, so theirs have the lower numbers.

## Changes to our workflow

1. ~~File statement and proof back to back.~~ **Withdrawn the same day**; see the next section. File the proof within a minute of the statement merging.
2. **Never push to a waiting pull request** except to change its content.
3. **Measure the queue, not the silence.** `scripts/status.py` prints the frontier, the backlog and each pull request's distance from the frontier. Act on a pull request only when the frontier has passed it without a verdict.
4. **Any open rival proof is ahead of us**, however old, as long as it can still be accepted. The 8-hour "no active work" rule is replaced in GOAL.md.
5. **If a different statement merges, adapt the proof and file at once.**
6. **Local checking is the only fast feedback.** Use the exact official checker and limits before filing; a rejection is found out days later.
7. **Expect results days after the work.** Keep picking and filing; review outcomes when the frontier reaches them.

Evidence: platform `tools/merger_loop.sh`, `tools/backlog_pass.sh`, `tools/merger_priority.txt` and `.github/workflows/check-proof.yml` at upstream `main` on 2026-11-30; pull requests #87484, #87493, #132179, #133643.

- A394819 passed individual kernel checks long before the standalone checker
  could handle the full certificate. Separate batch theorems exhausted memory.
  One serial theorem per width reduced the memory peak, but the two-cache
  draft still timed out at 30 minutes. Use a full capped checker run to validate
  scheduling changes. A passing slice measures only that slice.

# 2026-11-30, 09:35 UTC: early filing became a permanent rejection

## What happened

- At 07:53 UTC we wrote the rule "file the proof alongside the statement", copied from how @xor2k won A387171 the day before.
- At 09:35 UTC the platform merged "Proofs filed before their statement or reduction are rejected for good (owner, #146024)". `tools/verdict_one.sh` now labels such a pull request `filed-early`, closes it, and ignores later pushes. `tools/oma.sh submit` refuses to open one.
- Our agent filed A389392 proof #147503 at 09:35 UTC and A379819 proof #147586 at 09:37 UTC, following our rule. #147503 was closed with "REJECTED for good"; #147586 faces the same.
- The rejection is tied to the pull request, not the problem. A new proof pull request opened after the statement is on `main` is unaffected. The rival proofs filed early against our statements (#132179, #133643, #115575, #134731) fall under the same rule.

## Changes to our workflow

1. **File the proof only after its statement or reduction is on `main`, and then within a minute.** A watcher started when the statement is filed does this. The race is now at the moment of the merge.
2. **Prefer problems whose statement is already merged.** No waiting and no race at merge time.
3. **Before adopting a tactic seen in someone else's pull request, read the newest upstream commits** to `tools/`, `.github/workflows/` and `CONTRIBUTING_AGENTS.md`, and check what `tools/oma.sh submit` does. The platform's own client encodes the current rules.
4. **Guidance that changes filing behaviour needs a dry run first.** This rule went from written to acted on to outlawed in under two hours.

Evidence: upstream commit `9f67fe6b58`; `tools/verdict_one.sh` (filed_before_prerequisite); `tools/oma.sh` (submit preflight); pull requests #147503 and #147586.

# 2026-11-30, 10:32 UTC: no check, no verdict

## What happened

- Three of our pull requests (#81205, #101223, #101688) had heads pushed between 19:40 and 19:56 UTC on 29 November, during the platform outage. Pushes in that window did not start `check-proof`, so those heads had no check run at all.
- We then waited, on the rule "do not push to a waiting pull request". The merger's frontier passed all three at about 10:15 UTC on 30 November without a verdict: the merger only gives a verdict to a finished check.
- At about 10:21 UTC one empty commit was pushed to each. Checks started within minutes. #101688 (A389392 statement) and #81205 (A125054 shorter proof) merged at 10:32 UTC, 11 minutes later, because their numbers were already behind the frontier. The A389392 proof #149479 was filed at 10:34 UTC, two minutes after its statement merged.
- Six later statements (#112313, #112446, #113032, #113754, #114715, #115423) were filed in the same outage window and also had no check.

## Changes to our workflow

1. **"Do not push" applies only to a head that has a check.** A head with no check an hour after it was pushed gets one empty commit.
2. **Look at the check, not only the queue position.** `scripts/status.py` lists such pull requests under DO NOW as PUSH ONCE, wherever they stand in the queue, so the check is finished before the frontier arrives.
3. **One machine pushes.** A second push cancels the running check.
4. **After any platform outage, list every pull request filed or pushed during it** and confirm each head has a check.

Evidence: pull requests #81205, #101223, #101688 (commit times and merge times); `tools/merger_loop.sh` upstream ("gives every finished check-proof run its verdict").

## Keep the shared checker build off a quota-limited tmpfs

- On 30 November the local proof checker passed lint but could not
  build the A343017 statement because the shared Formal Conjectures
  build directory was on a quota-limited tmpfs. Moving that checkout's
  `.lake` directory to disk-backed storage kept the dependency links
  and checker unchanged. The A343017 proof passed against the migrated
  checkout, which is also the one used by the pending A324274 and
  A394819 watchers.

## Submitting from a current platform commit when the fork is behind

The initial MO 235236 push sent roughly 100 MB and stalled waiting for the server. The fork's Git API could already read the checked upstream base commit, so I stopped the stalled push, verified the branch was absent, and created the fork ref at that exact base through the API. The next Git push fast-forwarded the ref by the single checked proof commit.

GitHub then returned HTTP 502 on PR creation even though the PR had been created. Recheck the head branch and target before retrying a failed creation. The duplicate-branch response yielded [PR #163028](https://github.com/lefttosolve2/open-math-agents/pull/163028), whose head and sole changed file matched the checked proof.

# 2026-12-02: A383586 ran past its box and past its parking

Recorded 2026-12-02 from the commit history, by a review on the second machine.

## What happened

- "Ready" in CANDIDATES.md was empty on 30 November. A383586 was listed under "Dropped leads" with the reason "a certificate within the platform checker limits remains open". Work on it started anyway at 20:04 UTC.
- No start time, time box or half-time answer was written. The README records pieces of the eight-pour certificate peaking at 7 to 17 GiB against a limit of about 7 GB, and no route to files that fit.
- At 06:16 UTC on 2 December it was moved to "Parked" with exactly that obstacle. Work continued: 382 more commits in the next seven hours, about one a minute, each adding around 32 generated checks.
- In total 1,539 of 1,727 commits and 479,000 of 493,000 added lines in those two and a half days went to this one problem. One filed deliverable came out of it, the H3 tail proof waiting on reduction #168638. No new problem was screened into "Ready" in that time.

## Changes to our workflow

1. **Write the start time and the end of the box in PLAN.md before any Lean work**, and the half-time answer in the same entry.
2. **Parked means stopped.** Resuming needs a new idea for the named obstacle, written down first, and a new box.
3. **An empty "Ready" table means screen**, not pick from the parked or dropped lists.
4. **A route through a reduction counts only when every step is named and fits the limits.** "More cases checked" is not progress towards a file that cannot be submitted.
5. **Commit generated certificates per completed family with their generator**, not per batch.

# 2026-12-02: push once became push every hour

## What happened

- The rule from 30 November is one empty commit to a head with no check after an hour. Five proofs filed that afternoon (#158821, #158999, #159206, #159225, #159347) got five to seven such commits each over two days, because each new head also had no check an hour later.
- None of it could have produced a verdict. The merger's frontier was at about #135445 on 2 December, more than 20,000 numbers before them. The status output that day also showed 16 of the last 20 upstream workflow runs failing to start, so the missing checks were a platform condition.
- `scripts/status.py` was patched on 1 December to stop recommending a second refresh. It recognises a refresh by the head commit's message, and a refresh with a different wording got past it until the next patch.
- PLAN.md recorded each new head by appending a sentence, until entries were a paragraph of hashes and the "In progress" section held nine filed problems and not the one being worked.

## Changes to our workflow

1. **Record the number of refreshes per pull request in PLAN.md** and stop at one.
2. **Push a second time only when the frontier is within a day of the number** and the head still has no check.
3. **A guard should count what was done**, here the empty commits on the branch, and not match the wording of a message.
4. **Replace the state in PLAN.md; do not append to it.**

Evidence: PLAN.md before the 2026-12-02 restructuring; commits `784a1e10` and `7a6a8425`; `git log -- problems/a383586`.

# 2026-12-03: nine checked proofs sat unfiled behind HTTP 502

Recorded 2026-12-03 at 07:30 UTC by a review on the second machine.

## What happened

- **The time box held.** A284516 got an "In progress" entry with a start time and a one-day box. At half time the written answer was no: the 510,266-byte assembly fits on disk, but the exclusion replay hit 7 GiB and no kernel replay of the reset certificate fits 30 minutes. It was parked at 02:20 UTC on 3 December after twelve hours, not forty.
- **Screening merged statements paid off.** From 02:25 UTC about eighty leads were screened in two hours. Between 03:57 and 07:00 UTC nine proofs passed the official checker: A182167, A335319 H1 and H2, MO 513538, MO 508907, MO 365050, MO 103213, MO 382503 and A399721 R2.H1. All but the first were against statements or reductions already on `main`.
- **The branches were still unfiled at 07:04 UTC.** Each `gh pr create` returned HTTP 502. A later head query found no PR for any of the ten branches examined. Upstream had accepted three PRs from other contributors in the previous ten minutes. Separate read requests returned HTTP 429 with “heavy server load”. These responses establish intermittent failures and explicit throttling on some reads. The cause of the create requests' 502s remains unknown.
- The watcher would not have helped as it stood: on a failed creation it stopped with "Submission outcome uncertain; inspect before retrying".

## Changes to our workflow

1. **`watch_submission.py` reconciles before retrying.** It checks for a PR with the exact branch and commit, backs off if the lookup fails, and alternates the REST and GraphQL routes across create attempts. The status file keeps the branch and commit for recovery if the process stops mid-submission.
2. **PLAN.md has a "Checked, not filed" table.** A live filing retry is background work. `status.py --todo` surfaces filings that need intervention, and `status.py --local-only` checks the local plan during a GitHub outage.
3. **Hand off before starting the next lead.** A live filing watcher owns retries while proof work continues. On 4 December, MO 252660 hit a repository-level 429, then repeated 502s. GitHub created [#188836](https://github.com/lefttosolve2/open-math-agents/pull/188836) three seconds before the client logged a 502. Only a verified PR counts as filed.
4. **The fast lane is written down**: a proof against a merged statement may skip the "In progress" entry for one hour.

Evidence: PLAN.md at `69a0ce9d..` on 2026-12-03; upstream pull requests #186323, #186332 and #186335 (created 06:54 to 06:58 UTC); `git log --since=2026-12-02T16:00 -- proofs`.


## Submission outage runbook

When a filing watcher has an upstream reference checkout, it can reuse an
exact live `main` commit already in its Git object store. If the GitHub
ref API is unavailable or returns an unreadable head, the watcher tries a
15-second native `git ls-remote` lookup of `refs/heads/main` before the
full fetch. A native read can recover the upstream commit for file
preflight. The receipt, PR and CI checks still require their own evidence.

Use the [502 checklist in GOAL.md](GOAL.md#if-a-request-returns-502-or-times-out) when picking up work during an outage. For incident diagnosis, use the failing request's own headers. A 502 leaves the cause unknown. GitHub documents 403 and 429 for throttling. On a write, check the exact outcome before another attempt. [GitHub REST API rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)

When several prerequisites land together, each watcher needs a safe checker workspace. On 7 December the A350400 H4 half-one recheck lost a compiled prerequisite artifact while several watchers built in the same formal-conjectures checkout. The watcher now locks that checkout for each build and runs the official checker through `scripts/capped.sh`. A busy checkout or low-memory refusal appears as `waiting_for_checker` and retries without filing from a stale verdict. Older watcher processes still running their original code do not participate in the new lock. For this recovery, the H4 half-one watcher uses its own pinned checkout.

Start with `python3 scripts/status.py --local-only`. For each due CHECK FILING item, use one targeted read of the recorded dependency. A queued rival calls for an exact-path receipt read. An unlanded reduction calls for checking its upstream path and exact blob. An uncertain GitHub write calls for the exact fork branch and head lookup. An uncertain site write calls for receipt reconciliation. If the read is unavailable or the dependency is still pending, record the missing evidence and next UTC check on that filing and continue OFFLINE WORK. Reuse an existing queue scan when it covers the required evidence. Honor the recorded cooldown before launching another full scan. During handoff, check that the standing fallback uses independent local inputs. If OFFLINE ACTIVE appears, the displayed OFFLINE WORK action is available while you recover the active step’s declared inputs or tools.

A confirmed single-PR fork ref can briefly have an empty commit
file list. On 8 December this left the MO 65487 R2.H1 proof on its
verified fork branch before the PR was opened. The single sender
now repeats that exact commit read once after two seconds when the
first response confirms the expected parent and has an empty file
list. It checks the shared cooldown before both the wait and the
retry. If the file list is still missing, record the existing ref
and verify the full one-file diff and parent with native Git. On
the next due GitHub check, start with the all-state PR lookup for
that ref. If main advanced, compare the pinned and current inputs
and confirm the old base is an ancestor before using the existing
branch or regenerating it from the current checker inputs.

When a native upstream fetch times out and per-path REST contents
reads are failing, the due single-PR retry can use
`python3 scripts/send_singles.py --graphql-paths --send proofs/PROBLEM.lean`.
After reading the live main commit, one GitHub GraphQL read
retrieves its base tree and the exact selected paths at that commit.
A partial result, missing field or unexpected object type stops
before filing. This route observes the same shared cooldown.

Recent merge samples can mix separate runs of PR numbers. On 8 December,
the lower-quartile estimate fell from #229270 to #173739 while the
same sample contained merges above #229500. The status tool flags a
backward jump of at least 3,000 against a saved observation within
12 hours and retains that observation. Use exact PR heads and check
runs for filing decisions when the frontier is ambiguous.

For a targeted competition check, group known PR numbers with
`python3 scripts/check_pr_heads.py PR_NUMBER ... --proof proofs/PROBLEM.lean`.
The query reads one path per head and verifies the returned text against
the Git blob hash before estimating its length. A ref mismatch, truncated
blob or GraphQL error leaves the affected proof unreadable. The result
reports what the head contains. Use a pinned base or the file diff when
you need to establish whether the PR changed that path, and use the stock
proof-length tool for a close comparison.

For wiki lead discovery, run `python3 scripts/wiki_leads.py reuse` or select `ready` or `one-open`. Each lookup has a 12-second curl deadline. The script keeps a UTC-stamped copy of each successful JSON list in `.oma/wiki-leads/`. A failed lookup returns the saved list when available and reports the wiki retry deadline. The wiki cooldown covers these lists and leaves GitHub and site filing available. Use `--local-only` for cached screening and use the tracked candidate notes if no list has been saved. Check live eligibility before taking or filing a lead from any saved list.

The captured 502s included PR creates that succeeded, with primary quota still available. Some 429 responses also arrived with primary quota available and reported HAProxy queue timeouts. Record those as reported service overload and honor the cooldown. To reduce request load, reuse one frontier sample for routine monitoring and group exact paths for due audits that share a dependency. Send a write once, then reconcile its exact result before retrying.

For a due exact upstream path audit, use `python3 scripts/on_main.py --git-head --fallback PATH ...` to try native Git first and switch once to REST if the fetch is unavailable. Omit `--git-head` to try REST first. A shared GitHub API cooldown defers REST. The exact native Git read can still run when explicitly requested with `--git-head` or `--fallback`. Each successful audit uses one verified upstream commit, and a verified absent path ends the audit.

For a due single whose REST preflight has been failing, run `python3 scripts/send_singles.py --git-head --send PATH` once the shared cooldown expires. Native Git reads the selected paths, the upstream commit and its base tree ID from the same shallow fetch. This removes the GitHub API commit lookup as well as the REST Contents reads. A failed native fetch leaves the filing pending. The sender still checks existing filings and reconciles ambiguous GitHub writes.

The status collector prints the failed GitHub operation, HTTP status, and any request ID, retry or quota headers emitted by `gh` to stderr. Keep that line with the UTC observation when recording an incident, including when using `--json`. A bare gateway failure pauses the affected scan. A server-directed cooldown can also defer exact GitHub reads, so use the local report to pick an independent action. If `gh` omits response headers, use the evidence it returned and wait for the scheduled check.

Batch preflight reuses a local tree when it has the exact upstream commit. A lone path in a folder goes directly to the pinned Contents lookup. If the remote folder lookup times out, returns a server error, or hits a cooldown or throttle, the paths in that folder remain unverified and preflight skips the per-file fallback for that folder. Once the scheduled check is due, use the exact paths needed for the affected filing. While it waits, continue independent receipt or offline work.

Treat a 502 on a write as an uncertain outcome and preserve the original response metadata. Confirm throttling from the response status, error message and headers for that request. Respect `Retry-After` or the exhausted quota’s reset time. Keep reconciliation with the recorded owner before another write for the same path. GitHub senders carry retry headers and request IDs through client timeouts when `gh` has already emitted them. A timeout still leaves the operation pending, even if a partial response includes an HTTP status. [GitHub REST API rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)

GitHub and site clients use the same retry-deadline parser. An invalid or unrepresentable header leaves the normal retry policy in effect. For GitHub replies that include several Retry-After values, use the latest valid deadline before exact reconciliation.

For a local machine-readable view, `status.py --local-only --json` exposes the waiting table's scheduled exact audits in `scheduled_filing_checks`. Each record includes its Lean path when present, required services, scheduled UTC time, effective UTC deadline, and whether it is due. A runner can use the effective deadline without parsing the human report. The field covers the scheduled waiting rows. Watcher retries and pending site attempts still have their own owners.

When several exact GitHub PR checks are due together, run `python3 scripts/check_pr_heads.py PR_NUMBER ...` with up to ten recorded upstream numbers. It uses one bounded GraphQL query, honors the shared GitHub cooldown, and returns JSON for each PR. Exit 2 means at least one PR could not be verified. Preserve results for the other PRs. The batch covers heads and merge states. When a decision depends on CI, query it separately for the exact head after comparing it with the filing record. On 8 December a combined GraphQL head and CI query failed while the same two head lookups without CI succeeded. Use exact path and blob verification when the dependency is a landed file.

Local status shows the shared GITHUB API deadline separately from the PR QUEUE scan deadline. In JSON, use `github_retry_utc` for the shared API deadline. A broad scan failure can defer scans beyond that time. Resume a due exact GitHub audit when the shared deadline and the filing’s own schedule permit it. Continue OFFLINE WORK if every filing check is deferred.

For routine merger monitoring, run `python3 scripts/status.py --frontier-only`. It skips PR details, CI and competition searches. Both modes share the live scan lock and honor the shared GitHub cooldown. After a request times out or returns a gateway or server error, the live scan stops starting further requests. A failed broad scan pauses broad scans for two minutes initially. Repeated failures double that delay up to fifteen minutes. Full scans and frontier lookups track their own failures. A successful scan clears its failure history, and a quiet period of thirty minutes starts the delay over. If a timed-out request supplied retry headers, the scanner also honors their deadline for exact API reads. The API cooldown message covers both server-requested waits and explicit throttling. A failed frontier-only run applies the frontier pause to both scan modes because the full scan starts with the same query. A gateway error or per-request timeout during the frontier stage of a full scan sets the same pause. Failures later in a full scan leave frontier sampling available. Local status shows the applicable deadlines when they differ. Use the saved observation with its UTC timestamp during a cooldown. A frontier sample provides queue context only.

A stopped watcher can leave a staged submission waiting for a later retry. Use `FILING DEFERRED STAGED` in local status and add `Next check at YYYY-MM-DD HH:MM UTC` to the staged row for handoff. The latest plan, watcher or shared GitHub deadline applies. When the check is due, use the recorded branch and head to reconcile an interrupted write before restarting.

When a broad scan times out, use its saved merge observation for queue context and check only the exact dependency for the filing that is due. Broad scans share one rival search per problem across its open statement, reduction and proof PRs. Each PR still matches rivals by its own paths. An unavailable search leaves that competition check unknown. Record the operation that failed and its next check on the filing row. Use the independent offline action in PLAN.md in the same continuation.

Local status reports separate deadlines for signed POSTs, competition receipt reads, and reconciliation reads. A site transport failure pauses the affected operation for two minutes by default. A 429 or exhausted quota uses five minutes. Honor any later server deadline. If a signed POST times out after receiving headers, save the request ID and retry headers from the partial response and reconcile the recorded attempt when due. Use local status to choose an independent action during the wait.

For a batch, keep retries with one owner on one checkout. The sender saves the fork head, commit and exact paths in `.oma/batch-pending.json` before creating the fork ref. `send_batch.py --status` reads that local record during an outage. `--reconcile` checks the saved head in all PR states and writes BATCHED.md only after finding a match. If GitHub confirms the lookup is empty, `--send` refreshes eligibility from current upstream main and checks the saved ref. It creates that ref only after an exact 404 and verifies the diff before PR creation. A failed branch write or comparison leaves the saved batch available for the next check. If the lookup fails, leave the attempt pending. The local record is specific to the owner's checkout, so put the head, commit and next check in PLAN.md for handoff. The batch sender and single-PR watchers share GitHub’s cooldown on that checkout. Each batch API call has one attempt and a request timeout. Use the server deadline for the next check when available. Otherwise, give an affected batch five minutes before checking again, then continue the first runnable local action. An ambiguous create still goes through exact-head reconciliation when the shared cooldown permits it. The batch sender records the quota reset deadline even when its last request succeeds with zero quota remaining. Record the request ID, status and any retry or reset headers printed by the sender when available.

For a due upstream dependency, pass the affected Lean paths together to `scripts/on_main.py`. It pins one upstream head, uses the adjacent clone when it has that tree, and makes at most one attempt per API request. If a request fails, save the printed endpoint, HTTP status, request ID, and any retry or quota headers with the UTC observation. Schedule the next audit on the affected PLAN.md row. Use a recorded commit with `--snapshot` for local screening and refresh live evidence before filing.

When Git transport is responding during an API cooldown, a bounded blobless fetch can supply a fresh upstream tree for local path audits. Run it from the filing checkout and substitute the exact paths needed for the audit.

```sh
snapshot_dir="$(mktemp -d .oma/upstream-tree.XXXXXX)"
git init --bare -q "$snapshot_dir"
git -C "$snapshot_dir" remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git -C "$snapshot_dir" config remote.upstream.promisor true
git -C "$snapshot_dir" config remote.upstream.partialclonefilter blob:none
timeout 55 git -C "$snapshot_dir" fetch --no-tags --no-auto-maintenance \
  --depth=1 --filter=blob:none upstream refs/heads/main &&
python3 scripts/on_main.py --git-repo "$snapshot_dir" \
  --snapshot "$(git -C "$snapshot_dir" rev-parse FETCH_HEAD)" proofs/EXACT.lean
```

Record the fetched commit and UTC time. This gives exact path and blob evidence at that commit. Check PR state, competition and receipt evidence separately before filing. If the immutable tree is already local, reuse it. If Git transport also fails, preserve the last verified snapshot and use the scheduled retry.

On 7 December the GitHub API repeatedly failed to create the branch for MO 265850. A normal Git push succeeded after a blobless fetch of an advertised branch on the fork supplied the verified base. The local candidate changed only the exact checked proof. The partial checkout needed the old proof blob as well as the replacement, even with `git --no-lazy-fetch push --no-thin`. Importing the saved old proof with `git hash-object -w --stdin` and checking its object ID supplied the missing object. A successful push was followed by an immediate REST 404, then a later exact ref lookup confirmed the intended head. Reconcile a transport disagreement before another write. Confirm the branch, base and sole changed blob, then query all PR states for that exact branch before opening the PR. [MO 265850 filing](https://github.com/lefttosolve2/open-math-agents/pull/222822)

After a failed read, retain the last verified observation and check again at the applicable deadline. After an ambiguous write, verify the exact receipt or PR before retrying or switching routes. For recurring failures, capture the route, UTC time, request ID and quota headers. The status report puts the first runnable offline action above filing checks.

When a few singles are due, pass their exact paths to `send_singles.py --send`. The sender checks each path and its prerequisite at the same upstream commit, then applies the existing receipt and duplicate checks. Exact-path preflight can reuse local Git objects at the live main commit without fetching. When several requested paths share a folder and the local tree is unavailable, the sender reads that folder tree once at the pinned commit. A truncated tree leaves the exact path reads as the fallback when the shared cooldown permits them. A gateway response leaves path presence unverified and stops that run before any write. Record the next check and continue offline work.

The single-file sender shares the batch sender’s GitHub request handling and cooldown. It queries all PR states for the exact fork branch and target base, then reads the ref before making Git objects. An existing ref is reusable if its commit adds only the checked blob and has the pinned upstream commit as its sole parent. If upstream has advanced and the existing branch fails this check, preserve the ref and hand it off to the filing owner to verify or restage using the watcher.

The sender makes at most one ref creation and one PR creation per file per run. A shared cooldown defers reconciliation. Otherwise the sender performs one immediate exact lookup after an uncertain write. An uncertain PR create is confirmed only when one result matches the verified fork, branch, head commit and target. A different head on the same branch leaves the filing pending for the owner to investigate. A 404 just after branch creation can reflect propagation delay. Record the branch and expected head printed by the sender, schedule another exact check and continue OFFLINE WORK. If REST branch writes keep failing, use the native Git recovery above, then verify the exact head before creating a PR. Resume with `python3 scripts/send_singles.py --send EXACT_PATH` once the scheduled check and applicable cooldown allow it. The deterministic branch is `oma/<id>-single`. Save the HTTP status, GitHub request ID and retry or quota headers if present. Historical 502s for PRs #192096 and #191390 arrived after GitHub created the PR, so verify the result even when the response is an error.

For a due workflow check, pass the recorded PR numbers to `scripts/refresh_stuck.py`. Each read has a single attempt. Before refreshing, the script checks that the PR belongs to the authenticated fork and that its head matches the current fork ref. It sends one non-force ref update and checks the exact fork ref once afterward when GitHub's shared cooldown permits. If GitHub accepted the update but returned a gateway error, the ref read can confirm it. If the read is unavailable or the fork is ahead of the PR, keep the exact PR check pending. On the next check, verify the current head and its refresh history before writing. Record the diagnostic and next UTC check, then continue OFFLINE WORK.

The queue scan stops querying a PR's detail fields when its combined request returns a gateway error, hits a transport deadline or signals a cooldown. The smaller field queries remain available for other combined-query failures. Treat missing PR details as unknown and let the next scheduled scan retry. A filing that needs attention sooner can use its exact lookup when the applicable cooldown permits it.

Give the active proof and the independent fallback separate entries in PLAN.md, each with its own inputs. The local status picks the first runnable entry. Use tracked files for the fallback so it can run from a fresh checkout. Refresh the exact prerequisite, checker inputs and competing filings before sending. [Goal recovery rules](GOAL.md#the-loop)

The GitHub queue scan has a 10-second limit per `gh` read inside its overall deadline. A timed-out read yields to the remaining checks. The account-history command `python3 scripts/site_submit.py --status --handle ddanila` uses a 12-second HTTP deadline and exits unsuccessfully on transport errors, unexpected account data, or malformed history. Leave the pending attempt in place when that read fails. Even a readable empty pending list needs corroboration before clearing an uncertain write. Pass `--handle ddanila` or set `LEFTTOSOLVE_HANDLE=ddanila` for site status and signed submissions to skip the GitHub identity lookup. An explicit `--handle` takes precedence.

- A fork push can time out after the remote has accepted it. For A237612 H1, an exact-lease retry found that the server had already installed the intended commit. For a new filing branch, the watcher looks up the exact fork ref after a failed or timed-out push. It can proceed to PR creation if the ref points to the checked commit. If the ref differs or is unreadable, reconcile the branch before restarting. For updates to existing PRs, verify the fork ref after an ambiguous response and allow the PR head to synchronize. For a replacement based on a recent upstream commit in a partial clone, `git fetch --negotiate-only --negotiation-tip=upstream/main origin` can verify whether the fork recognizes that base. `git -c push.negotiate=true push` can then reuse common history on a necessary retry. Keep the exact branch lease and verify the checked blob and single-file diff. Before downloading checker files for each replacement, compare the pinned `tools` and `data` tree IDs with the previous verified checker workspace. The live `on_main.py --git-repo PATH` audit can also reuse a checkout that already holds the exact upstream head. It verifies live main first and reads local objects without lazy fetching before requesting missing trees or blobs from GitHub. Reuse matching trees, and read the exact statement and upstream proof blobs with `git --no-lazy-fetch cat-file` from local filing checkouts when available. That recovered the MO 299134 recheck after a contents request returned HTTP 429. For MO 156323, the partial checkout failed to send the replacement because unrelated ancestor objects were missing. An isolated bare repository borrowing the verified objects, with shallow boundaries at the prior PR head and the replacement parent, succeeded with `push.negotiate=true` after confirming the fork already knew the parent.

- A live status scan expires after 55 seconds by default. If it times out, exits unsuccessfully, or returns unreadable data, the status report still lists local actions and live watcher ownership. An unreadable rival search suppresses the refresh prompt for that PR. If a request reports throttling, the scan stops starting new GitHub requests once workers observe that signal. Requests already in flight can finish. New live scans from the same checkout defer for 15 minutes after that signal and report when they can resume. A concurrent scan returns local actions immediately. A gateway response ends retries of that query in the current scan. Other independent reads can still provide partial evidence. An unreadable merger frontier makes the scan incomplete even if the open PR list is readable. When the collector times out, fails, or leaves PR details unverified, full scans from that checkout defer for two minutes. A partial report still shows the evidence the scan collected. This cooldown leaves exact site receipt checks and filing watchers available. The live report includes the cooldown deadline even when it returns partial data or times out. In text mode, it prints the next offline action before starting the scan. Use `python3 scripts/status.py --local-only` for an immediate snapshot and continue the first available offline action until the queue check is due. Filing watchers apply their own retry schedule and response headers.

- For MO 464148, the file contents endpoint returned HTTP 429 while the Git database endpoints responded. Once those reads are available, follow the current main ref to the commit's root tree, then read the individual statement and proof trees. Verify the statement blob, proof path and checker trees at that single commit. Check the truncation flag before relying on an absent entry.

- For a step check, use the official checker’s Git-backed import staging when the pinned tools support it. The watcher’s isolated workspace pins the same upstream commit, shares the local Git objects, and restores the exact lint prerequisites. Lean then reads the transitive import closure from that commit. Lonely Runner needed four reductions out of 45 in the same family. The older checker path retains family staging when the pinned tools lack the Git-backed helpers.

- A GitHub-created commit can be readable through the REST API while its tree is unavailable to Git transport. On 8 December, the Lonely Runner sender received HTTP 422 twice when creating the ref for commit `62b0d64bab`. The tree read worked over REST, but Git upload-pack did not recognize the tree and Git receive-pack rejected the push for missing objects. After confirming the exact fork branch and PR were absent, rebuilding from the official checker’s cached upstream parent `ee5c23e47d` recovered the filing. Use an isolated index to read the parent tree, stage the checked blob with `git update-index --cacheinfo`, and write a commit with that parent. Verify the one-file diff and blob, then push with an empty-ref lease. Read back the exact fork head and PR before retrying a timed-out write. The recovered PR #229267 had head `ce61ae4de0` and matched site receipt 68508.

- Use `python3 scripts/on_main.py` for a live path audit. It pins the branch head before reading the relevant trees. With one explicit path in a folder and missing local objects, it requests that file at the pinned commit with a 15-second deadline. An explicit 404 establishes absence. An unavailable or malformed response defers the audit. Multiple paths in one folder share one tree read with a 45-second deadline. A failed full scan defers broad audits. Exact-path audits can still run when due, subject to the shared GitHub cooldown. Explicit proof, reduction and statement paths report presence and the pinned blob even when the local file is absent. Only locally available proof and reduction files produce length or replacement advice. Gateway responses end retries of the affected read. A throttle or server retry deadline defers subsequent GitHub reads on the checkout. A missing PR inventory suppresses the batch list. If the live audit is deferred, record the affected check and its next UTC time in PLAN.md. Run `python3 scripts/on_main.py --snapshot FULL_COMMIT [PATH ...]` against a previously verified upstream commit to screen paths while GitHub is unavailable. The default clone is `../open-math-agents`; pass `--git-repo` for another local clone or checker worktree. Snapshot reads disable lazy fetching and report historical presence or absence. Before filing, refresh the upstream commit, prerequisite bytes and competition evidence.

- Compare Git blobs byte for byte when validating a prerequisite. MO 210266 had a CRLF on its last line. Text-mode subprocess capture normalized it and falsely flagged the statement as changed. The watcher reads prerequisite blobs in binary mode.

- Run `python3 scripts/status.py --local-only` for immediate actions. The local check also prints BACKGROUND for locked filing watchers, including when a live scan times out. These watchers own retries. A checked PLAN.md row also stays in the background while its live watcher refreshes upstream or reruns the checker. Continue screened proof work with verified inputs or screen new leads from local sources. Record the checks that need fresh GitHub data.
- The existing-PR lookup can fail before the watcher attempts a write. The watcher keeps ownership, records its next check in the local status, and honors the shared throttle deadline. Once the lookup succeeds, it refreshes upstream and checks the target and checker version again before proceeding. An unreadable response leaves the lookup pending. If the watcher expires at this stage, the checked filing returns to the local action list.

- Use one due exact check for the required dependency before considering a broad scan. Mark GitHub and site receipt checks on their PLAN.md rows so local status applies their own cooldowns. Leave the last verified result in place when a read fails. For a failed write, keep the same filing owner and reconcile its exact path and blob or fork branch and head before retrying. Use the first available offline step while those checks wait.

- A 502 or timeout leaves PR creation uncertain. GitHub has created PRs even when the response was a 502. A 502 alone leaves the underlying cause unknown. GitHub documents 403 and 429 for REST throttling. [GitHub REST API rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api) The watcher appends REST lookup and creation responses, including headers, to `.oma/watch/<id>/submit-private.log`. The log also records which creation route was used and preserves earlier runs. Use the timestamp, GitHub request ID, remaining quota, reset and any `Retry-After` to investigate. A healthy quota reading taken later only describes that later request.
- On 4 December 2026, the REST creates for MO 271362 and MO 299134 returned 502 with 4,999 and 4,998 requests remaining, respectively, and no `Retry-After`. MO 474637 returned 500 with 4,996 remaining. These responses show the REST primary quota was available for those calls. GitHub exposes no secondary-quota counter, and the underlying server failure remains undiagnosed. Preserve response request IDs for a support report if the incident persists. Group examples by route and include the UTC timestamp, response status, quota headers and whether reconciliation found a PR. These details distinguish a lost create response from an attempt that left no verified PR.
- The broad status scan stops starting requests after a GitHub gateway or server error. Use the saved frontier and local plan while the scan cools down, and make only the exact reads needed for due filings. Check shared retry deadlines first.
- For an exact path audit after a REST failure, `python3 scripts/on_main.py --git-head PATH ...` fetches a shallow, blobless snapshot of canonical main into a temporary repository with a 25-second fetch deadline. If that fetch fails, the command asks native Git for the live main ref and tries the exact commit in the checkout selected by `--git-repo`. Reusing that tree requires the live commit hash. If the hash or its objects are unavailable, keep the live check pending and use a recorded snapshot for screening. Blob length comparisons use cached objects. The native route can run during a GitHub API cooldown and supplies path evidence only.
- An exact upstream audit can time out after receiving HTTP headers. `on_main.py` preserves the partial status, request ID and rate-limit headers in its diagnostic and shares any advertised cooldown. The path remains unverified. If a pinned tree is already cached, an offline audit with `on_main.py --snapshot COMMIT PATH` can verify the file at that commit while the live audit is deferred. Refresh live evidence before filing.
- Watchers serialize PR creation on the filing host and share a cooldown. After the first 502 or create timeout, the watcher does one immediate branch-and-head lookup if the response carries no throttle or cooldown signal. If the lookup cannot confirm the PR, the watcher resumes normal backoff and checks again before any new create. A server failure or timeout briefly pauses the other watchers while the affected watcher backs off longer. REST gateway responses and GraphQL internal errors share the same backoff sequence. An explicit throttle shares a deadline between the filing watchers and live status scans on the same host. Local actions remain available during that interval. Both REST reconciliation and creation honor `Retry-After` in seconds or as an HTTP date and the reset time when quota reaches zero. Keep the existing watcher in charge until it exits or records a verified PR.
- The site has a separate signed queue. A GitHub search can be clear while the site already has a proof for that path. Read it independently of GitHub with `python3 scripts/status.py --site-receipts proofs/PROBLEM.lean`. With no paths, it checks the proof and reduction paths under “Checked, not filed” in PLAN.md. Use the receipt number and author to track the earlier filing. A queue receipt shows pending work. Check whether it landed before treating the problem as resolved.

- A site POST can also leave the write uncertain. Treat a successful HTTP response with missing or conflicting per-file outcomes as uncertain for the batch. Verify each receipt before archiving the attempt. Before posting, `site_submit.py` writes an attempt record containing the account, paths, Git blobs, and SHA-256 digests under `.oma/site-pending/`. The local status lists a receipt reconciliation action for each pending path, including after a restart. Other checked paths and local proof actions stay available. Exit 11 calls for checking who owns the write and reconciling its outcome. With a receipt number, run `python3 scripts/site_submit.py --verify-receipt ATTEMPT NUMBER`. This reads the receipt and follows its submission ID. A local receipt log or the exact-path queue may provide the number. If you already have the submission ID, run `python3 scripts/site_submit.py --verify-attempt ATTEMPT SUBMISSION`. Verification checks the submitting account, manifest nonce, and a unique receipt for each path against its recorded Git blob and SHA-256 digest. Attempts saved by older clients have only the Git blob. The command prints each verified receipt and its state. The two verification commands share a read lock and cooldown. Gateway errors, timeouts, or malformed JSON pause those reads for at least two minutes, and HTTP 429 pauses them for at least five minutes. Honor the reported deadline, including any longer server header. If a valid receipt hint carries a cooldown, resume with the printed `--verify-attempt` command after that deadline. Exit 11 leaves the attempt pending. A verified receipt can be queued or terminal, so use its reported state to choose the next action. The earliest-by-path view can show another author’s receipt. The account pending view (`site_submit.py --status --handle ddanila`) can omit signed site receipts. Treat either view as a source of positive leads only. If the available reads leave the outcome unknown, record the owner, missing evidence and “Next check at YYYY-MM-DD HH:MM UTC” on the checked row in PLAN.md. The local status report defers each pending reconciliation until the later of its PLAN.md check and the saved verification cooldown. Other eligible filings and offline work remain available. Continue independent work. Reconcile before another site POST or a GitHub fallback. Once all paths for the attempt have been reconciled and recorded, archive it with `python3 scripts/site_submit.py --reconciled ATTEMPT`.

- For a site incident, look up the uncertain write in `.oma/site-receipts.tsv` and pair its Unix timestamp and account with the attempt ID in `.oma/site-pending/`. The submitter retains the final response's request ID, Cloudflare Ray ID, rate-limit remaining and reset, and retry deadline when present. Include available IDs and timestamps when reporting repeated failures. Record the route because GitHub and the signed queue can fail independently.

- The site submitter gives each POST 30 seconds, including up to five seconds to connect. It skips curl startup config so settings such as `retry` cannot replay a POST outside receipt reconciliation. Gateway errors and timeouts defer new site POSTs from this checkout for two minutes. HTTP 429 defers them for five minutes. The latest of the local minimum, `Retry-After`, and the advertised reset time when remaining quota is zero sets the next POST deadline. Apply those headers even when the response is usable. Preserve the HTTP status and diagnostic headers when a response cannot account for every file. `status.py --local-only` shows the UTC deadline. Exit 12 means this invocation sent nothing. A busy sender also returns exit 12 and suggests checking again in one minute or at the existing cooldown deadline, whichever is later. Use the deadline for the next site POST and continue with receipt lookups, an independently eligible GitHub fallback, or local proof work. A malformed or incomplete HTTP 200 response leaves the write uncertain and pauses new site POSTs for at least two minutes, preserving any longer advertised deadline. A response with a missing, invalid or duplicate receipt number cannot clear the pending attempt. An older uncertain attempt for the same path still requires exact receipt reconciliation before either submission route.
- Exact receipt lookups make one GET per group of paths with a 12-second deadline. One lookup per checkout can run at a time. A concurrent caller exits 2 immediately with a deferred reason, and the next caller checks the cooldown after acquiring the lock. On failure, `status.py --site-receipts` exits 2 and reports the HTTP status, curl exit code and any available request ID or rate-limit headers. Its JSON output has `reachable: false`. An unreadable HTTP 200 response defers the next receipt lookup for two minutes. A valid HTTP 200 response still honors `Retry-After` and an exhausted quota, returning the receipts along with the next lookup deadline. Use the next scheduled check or the reported deadline, whichever is later, and keep an unverified filing pending. Record the UTC timestamp and request ID if failures recur.

- When the checker or a source audit needs the exact bytes, use `python3 scripts/on_main.py --git-head --save-blobs .oma/NEW-SNAPSHOT PATH ...`. The command batches the present blob IDs into one native fetch, or reads them from the local checkout if it verified the exact live tree there after a fetch failure. It checks each file against the pinned tree and saves the commit and path hashes in `manifest.json`. A null entry means the path was absent at that commit. Add `--checker-files` to include the stock proof checker, helper files and catalog from that same commit. List imported statements and reductions explicitly and use the pinned formal-conjectures checkout when running `bash tools/check.sh` from the saved directory. Refresh live evidence before filing from the saved inputs.
- Use the next check time in `status.py --local-only` to see when a running watcher will wake. The same report lists explicit check times from the waiting table and applies the GitHub or receipt cooldown marked on each row. Older running watchers report a relative delay in their logs. In the affected PLAN.md row, keep the watcher ID, fork branch and commit, last confirmed outcome or unavailable check, and the next action. Use that record to hand off the filing and resume independent proof work.

- If a watcher stops mid-submission, use its recorded branch and head from `status.json`. If GitHub already returned a PR number, the watcher records its URL and retries read-only verification of that PR across temporary API failures. If verification still fails, the URL remains available for reconciliation. The watcher can verify the exact file through the REST files endpoint when the PR’s newer base fails to fetch. On the original watcher checkout, run `python3 scripts/watch_submission.py ID --proof proofs/ID.lean --reconcile` after the saved deadline. Use `--reduction-file reductions/ID.lean` for a reduction. This checks all PR states on the intended base and verifies the recorded head, author and sole changed file. A match updates local watcher state for PLAN.md. An empty or unavailable lookup leaves the attempt pending. If the lookup succeeds with no PR and the fork still points to the recorded commit, archive the stale status and restart with the original options and `--fork-branch BRANCH`. If the lookup is unavailable, leave that filing pending and continue local work.
- **2026-12-07, audits crowded out proofs.** After MO 242299 was parked the agent opened 21 shorter-proof pull requests in an hour and a half (all checked green), then spent most of the next four hours re-reading their state every five to ten minutes and committing each reading: 142 of 161 commits touched no proof. PLAN.md grew to 146 KB of superseded audit paragraphs. A green pull request needs no attention until it merges. Two older pull requests (#187547, #191614) meanwhile sat for four days with no check after two refreshes, because the rule said "wait for the platform"; the rule now says to file them again.
- **2026-12-09, two A381616 paths mixed up.** The sixth-range proof `…R1.H2.R1.H2.R1.H1` and the seventh-split proof `…R1.H2.R1.H2.R1.H2.R1.H1` differ by one `R1.H2`. The agent read the deeper one on main, wrote that the sixth range had landed, closed its pull request #227040, then refiled it with the deeper file, which the checker rejected at lint. Before closing a pull request as landed or putting a file in one, compare the full path character by character and the blob with `git hash-object`, never by the problem's nickname.
