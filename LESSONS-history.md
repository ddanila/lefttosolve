# Lessons: history

The stories behind the rules in [LESSONS.md](LESSONS.md), in the order they were recorded. Read a section when a rule links to it.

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

## Historical submission notes through December 12, 2026

These observations explain previous decisions. Use [the current policy](GOAL.md#filing) for new submissions.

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
