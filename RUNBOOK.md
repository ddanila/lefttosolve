# Agent runbook

[Clock](#daily-workflow) · [Discovery](#discovery) · [Filings](#filings) · [Refresh policy](#refresh-policy) · [Outages](#outages) · [Review](#review)

## Daily workflow

Start with `python3 scripts/status.py --local-only`. Keep one timer per checkout. Use the exact path throughout. This example shows separate commands to run at the corresponding milestones.

```sh
python3 scripts/pace.py start triage root proofs/mo-123.lean
python3 scripts/pace.py stop "finite witness looks feasible"
python3 scripts/pace.py start screen root proofs/mo-123.lean
python3 scripts/pace.py stop "all six screens passed"
python3 scripts/pace.py start fast root proofs/mo-123.lean
python3 scripts/pace.py half yes "witness equality remains" "norm_num on the explicit witness"
```

Choose the stage and lane in [GOAL](GOAL.md#time-boxes). Supply a reason after the path for `exceptional`. Use `start maintenance maintenance queue` for grouped maintenance. Use `pause` and `resume` around breaks. Time runs until explicitly paused or stopped. On transfer to another machine give the next owner the remaining budget and journal history.

`half no "obstacle"` stops the timer and parks the target. For other exits use `stop "reason" --state interrupted`, `parked`, `dropped`, `completed` or `deferred --minutes 120`. Record obstacles in PARKED.md. Only a parked target with a documented breakthrough can use `start ... --new-idea "reason"`. Complete the filing record when the checker succeeds.

## Discovery

Run `python3 scripts/pipeline.py --live --limit 10 --pages 3`. The first run compares upstream main with the local upstream/main ref. Later runs report changes. Use `--all` for the whole inventory or `--offset N` to move through candidates. Offline mode uses local Git objects and cached wiki pages. The scan never takes leases. Live scans flag pending enclosing proof PRs for tracked files separately from exact receipts. Verify flagged PRs on GitHub before changing the ledger.

When a parent PR is near the merge frontier, run `python3 scripts/check_pr_heads.py --parents` before a slower live scan and between proof jobs. Local status shows the oldest tracked parent beside the saved frontier. One read checks the ten lowest PR numbers with checked children that have no recorded rival or covering proof, even before the next routine review. A merge alert names the affected children. Verify the exact files on main and follow [filings](#filings) immediately. An unavailable row still needs a live check. The command leaves the inventory unchanged.

Live scans print matching tracked files and newly available prerequisites before slower competition checks. These reminders repeat until the ledger reflects the landing or a hold. Verify the merged PR, file hashes and live competition before acting.

If Git cannot fetch the live tree, discovery asks the GitHub API for the main commit under the shared cooldown. It checks the lint and filing clones for that exact commit before requesting directory listings from GitHub. It checks each directory against its Git tree hash, starting with the root from the commit. Successful Git and API reads cache the three large folder listings under `.oma/discovery-trees/`. Only matching, reverified listings can be reused. A missing or truncated response for a required directory leaves the live scan unavailable. Use the offline scan for ranking and repeat live checks before filing.

To search by theorem shape, run `python3 scripts/pipeline.py --live --local-routes --root-pattern '^: (?!.*∀)∃ .{1,60} : (ℕ|ℤ|Finset|Fin |ℚ)' --limit 25 --pages 1`. This example looks for short existential binders. The expression matches the text between `theorem main` and `:= by` with whitespace collapsed. It is a text filter, so inspect the actual claim. The scan starts from the full pinned tree and runs normal competition checks only for matching roots. The scan reports how many statements it skipped because the local text was missing, stale or unrecognized. The saved `inputs` list tracks changes to statements and reductions only. It cannot tell you whether a proof has merged.

Use `python3 scripts/pace.py pick root` or `pick closure` instead of manually starting triage to time the next unused preliminary lead. The shortlist expires after 15 minutes. Claim and check the chosen lead before working on it.

For older sparse lint clones, run `git -C .oma/upstream-lint sparse-checkout add content` once to include both review files. Discovery filters roots and their descendants using the pinned settlement files, solved status overrides and known results in the maintainer and community reviews. A maintainer confirmation takes precedence over a community vote. Claimed results alone stay visible. Live scans recover stale or missing review and settlement files in one native Git fetch. If it fails, the scanner tries raw GitHub at the same commit and checks each blob hash. Offline scans use local files and local Git objects only. Unverified records trigger a warning. Check the current files and the live desk before starting a proof.

With `--local-routes`, a reduction matching the pinned Git blob can identify a single remaining step after all siblings have landed. The scan also checks that step and its next possible reduction when screening the root or any enclosing step. A pending submission prevents duplicate work while it is under review. It does not establish a merge. Missing replies leave the screen unknown.

The local shortlist in `.oma/pipeline.json` combines fresh and older roots with possible tree closures. The scan checks exact and enclosing paths against pending PR and receipt feeds and a bounded sample of recent GitHub file lists including batches. It checks the first unused reduction number on each proposed node and any other direct reductions in that sample. The first GitHub query requests five files per PR. Larger batches continue in pages of 100 files while the PR stays open and both base and head commits match. If the initial query fails, the scanner retries the 40 PRs in pages of five. The first small page has a five-second timeout to leave about 40 seconds for direct lookups if the connection stalls again. If both initial reads fail, discovery lists 40 open PRs over REST and requests their files by number in groups of five. A failed transport read for one group gets one split into two and three PRs within the same deadline. It requires the same open state and base and head commits throughout. All three routes honor the shared cooldown and stop starting new pages after 45 seconds. An incomplete lookup, repeated PR or duplicate file within a batch leaves the lead unknown. It cannot certify absence from every batch. Only SCREEN counts toward the page target. RESEARCH flags potential difficulty. UNKNOWN includes missing statement bytes and incomplete checks. Feasibility signals are hints. Search `.oma/techniques.json` for local examples. Verify every borrowed argument.

Add `--search-prs` to a live scan to check older open PRs mentioning the root IDs of up to 30 top SCREEN candidates. The search groups proof and reduction paths by root and reads five matching PRs at a time, checking the files in each batch. It queues later pages behind the remaining roots. A changed result count, repeated PR or cursor, missing page or expired budget leaves the search incomplete. Keep confirmed competing paths even if a later page fails. A matching title alone never blocks a target. A matching file blocks it for two hours. Incomplete searches and candidates outside the search budget stay UNKNOWN. A failed grouped request, including a GraphQL error response, falls back to one lookup per root. If a single root still fails on its first page, discovery uses the remaining time for one REST search after the other roots. It checks up to five open PRs by number through GraphQL, fetching filenames without patches. Larger or incomplete results stay UNKNOWN. The search stops starting new requests after 45 seconds and respects the shared GitHub cooldown. GitHub indexing can miss PRs, especially batches whose descriptions omit the ID. Recheck before filing.

Add `--local-routes` to supplement cached wiki pages with single remaining steps from `.oma/upstream-lint/reductions`. The scan matches each file to the selected Git tree, follows nested reductions and skips problems closed by another complete route. It recognizes standard numbered hypotheses and either a `type_of%` conclusion or a nested conclusion naming the exact parent hypothesis, such as `OMA.R_oeis_a059958_R1.H2`. Missing files and other formats limit coverage. Check the actual reduction, wiki claims and competition before starting.

For wiki work use `python3 scripts/wiki_claim.py claim node NODE` or `claim reuse ID`. Skip held claims. If a reply is lost, follow [claim recovery](RECOVERY.md) after the cooldown. Run `beat` each loop, `release ID` on dropping and `submitted ID` after filing. On a lost claim repeat all checks. Keep at most ten claims. Inspect `https://wiki.lefttosolve.com/api/failures?target=ID` and record failed approaches according to the current platform instructions when authorized.

Use the platform desk's `tools/oma.sh next --problem ID --exact` for the selected lead and release unused leases. Look for actual changed files, including enclosing proofs and batches. Check the live frontier. Search `https://wiki.lefttosolve.com/api/search` for helper lemmas. Preserve attribution with `-- Source: LINK (via LTS Wiki)` or `-- uses note #N`. Promote only fully screened leads to Ready.

For reductions inspect the checker JSON's `hypotheses` array before filing. Upstream lint at `e56d127a8a` accepted a file while including the following `private theorem` in the displayed H2. A plain `theorem` immediately after the final hypothesis gave the correct boundary.

## Filings

1. Check the exact file with `python3 scripts/upstream_lint.py PATH` and the official checker under the [resource limits](GOAL.md#while-proving). Record the checked Git blob. Verify prerequisite and ancestor paths at one pinned commit using `python3 scripts/on_main.py --git-head --git-repo .oma/upstream-lint --ancestors --fallback PATH PARENT`. Recheck PRs, batches, desk and `python3 scripts/status.py --site-receipts PATH`.
2. Run `python3 scripts/inventory.py track PATH --blob HASH --evidence "checker, pinned parent, owner and next action" --prerequisite PARENT`. This records checked status and stops the matching clock. Use `--next-utc "YYYY-MM-DD HH:MM"` for a retry. Specify the service in evidence with `Next check via GitHub.` or `Next check via site receipts.`
3. When eligible and authorized use `python3 scripts/site_submit.py PATH`. Exit 0 acknowledges intake. Exit 10 needs per-file review. Exit 11 requires reconciliation of the uncertain write. Exit 12 means deferred. Verify handle, exact path, Git blob and SHA-256. Check each file’s state under `receipts`. A submission can stay `live` after a receipt is rejected for missing the 96-hour landing window. Reconciliation returns 10 for matched files needing review and 11 if any file remains unverified. Keep the expired receipt link and reason in evidence, clear its active number and recheck main and competition before considering a new filing. Never retry automatically. The single PR sender requires the same handle and receipt number first in the live queue immediately before writing. This check cannot rule out later rivals or competing PRs.
4. Repeat `track` with that evidence, `--receipt NUMBER`, `--competition clear`, `--platform ready` and only when explicitly authorized `--authorization granted`. Other competition states are `rival`, `covered` and `unknown`. Other platform states are `review`, `uncertain` and `deferred`. Default permission is `unconfirmed`. Never infer approval from a receipt, another filing or a timer. Preserve prior evidence when updating a record.
5. If the current platform accepts a follow-up PR and the user authorized upstream, prefer a single checked file. Preview with `python3 scripts/send_singles.py PATH`. Named paths check the live upstream ref and reuse its exact tree when available locally. Pass `--git-repo .oma/upstream-lint` to reuse the lint checkout. A missing commit triggers a shallow fetch. Add `--git-head` to stop if Git fails during a REST outage. Recheck competition immediately before `python3 scripts/send_singles.py --send PATH`. Use a batch only when current platform instructions require it or batches are being served within hours and that route is authorized. Keep at most one batch open. Never send both routes for the same path. A skipped file needs an explicit disposition. If the account-wide PR list fails for a single named ddanila filing, the sender checks the exact path and enclosing proofs in the pending feed and checks open rejections separately. An incomplete read or any matching PR stops that fallback. Recheck competition before sending as usual.
6. Verify head, diff, PR state and CI. Run `python3 scripts/inventory.py sync` to persist matching SINGLES.md links, then commit both records. For an existing PR, update the matching entry directly. On verified merge move the record to PLAN-finished.md. An enclosing solution or a rival merge requires review of any obsolete filings. A shorter replacement must save at least 5% and 20 counted characters, comply with current rules and use an authorized PR.

## Refresh policy

Use `python3 scripts/status.py --todo` for PR details and `--frontier-only` for merger progress. Inspect at 15 minutes. A check on the current head prevents a refresh, except a confirmed startup failure with zero jobs. Only the owning machine may run `python3 scripts/refresh_stuck.py NUMBER` on the verified fork branch. This command can push.

Allow the first empty commit after one hour without a check. Allow a second after six hours without a check only within a day of the observed frontier. Refresh the frontier first. Stop after two and report the blocker. Never automatically refile, close or reopen to force a check.

## Outages

For an existing single-file branch, the sender can recover from HTTP 500, 502, 503 or 504 on a ref or commit read. It checks the advertised fork ref with native Git when the ref read fails. If the commit read fails, a shallow fetch must verify the exact head, sole parent and single added file with the checked blob. Missing native output after a failed ref read leaves the branch unverified. Shared cooldowns still apply. Reconcile uncertain writes separately.

Keep service-specific cooldowns. Record the failing operation, UTC time, HTTP status, request ID, retry and quota headers, last verified result and next UTC check. Preserve the owner and attempted path, blob, branch and head. Check the existing result before another write. A timeout does not establish failure.

- For an uncertain receipt use `python3 scripts/site_submit.py --verify-receipt ATTEMPT NUMBER` or `--verify-attempt ATTEMPT SUBMISSION`.
- For due path checks use `python3 scripts/on_main.py --git-head PATH ...`. Offline use `--snapshot FULL_COMMIT` for screening only. Group exact PR checks with `python3 scripts/check_pr_heads.py NUMBER ...`.
- Use the independent offline action from PLAN.md while waiting. Review watcher state before resuming any stopped watcher. If all actions remain blocked for three consecutive turns, record the common dependency and recovery condition.

[Detailed recovery procedures](RECOVERY.md) retain incident-specific examples, including delayed visibility after a successful branch create. Follow the current filing and refresh policies above.

## Review

Run `python3 scripts/pace.py report --hours 72` for a wall-time summary. Live scans cache verified GitHub times for known one-file PRs. Other singles use ledger times. Site receipts, PRs and merged trees are separate measures. For other verified outcomes use `python3 scripts/pace.py result KIND PATH "evidence"`. Record tree closure once on the root. Use `lost-ahead`, `lost-behind` or `lost-unknown` according to checker completion versus rival filing. Record lint and checker rejections. Never infer authorship from matching bytes.

At the 24-active-hour alert, run `python3 scripts/pace.py report --active-day`. Check coverage, overdue filings, lost races, avoidable rejections, root rate and time mix. Record the decision with `python3 scripts/pace.py review "evidence and adjustment or rationale for retaining targets"`. This starts the next observation period. The journal lives in `.oma/pace.jsonl`. Lost or unrecorded time cannot be reconstructed from commits.

Each morning compare current upstream tools, workflows, `docs/site-submissions.md`, the platform join instructions and wiki agent guide. Recheck merger capacity after December 15, 2026.
