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

When a finite remaining obligation meets the [extension criteria](GOAL.md#time-boxes), write it and the new end time in PLAN.md. Before the current budget expires, record the extra active minutes with `python3 scripts/pace.py extend 10 "two intervals" "each earlier interval took four minutes"`. The original halfway check, elapsed time and per-file checker limits stay in force.

`half no "obstacle"` stops the timer and parks the target. For other exits use `stop "reason" --state interrupted`, `parked`, `dropped`, `completed` or `deferred --minutes 120`. Record obstacles in PARKED.md. Only a parked target with a documented breakthrough can use `start ... --new-idea "reason"`. Complete the filing record when the checker succeeds.

## Discovery

The scanner checks the [first line of a correction](https://github.com/lefttosolve2/open-math-agents/blob/a42a53cec290f20b0dba5331bd27847844cceafc/scripts/build_statements.mjs#L45-L56) against its pinned Git blob and the [site’s edition rules](https://github.com/lefttosolve2/open-math-agents/blob/a42a53cec290f20b0dba5331bd27847844cceafc/lib/corrections.ts#L11-L26). It skips superseded roots and their steps when suggesting new work. A live review shows the newest confirmed statement alongside the original filing. Keep existing PRs on their original targets. Check the new statement, its own submissions and the source problem before starting a separate proof. If the scanner warns that an edition is unverified, check both statements manually. An ID ending in `-c2` alone does not establish a correction.

Read up to ten statements or reductions from the last pipeline snapshot with `python3 scripts/read_lead.py statements/mo-65029.lean reductions/oeis-a263977.R1.H2.R1.lean`. Add `--live` for missing blobs. This uses the shared GitHub cooldown and stops remote requests on the first failure while continuing local reads. UNKNOWN means the bytes were unavailable or failed verification. Recheck current main before filing.

Run `python3 scripts/pipeline.py --live --archive` to look for completed work outside the filing inventory. This checks local proofs and reductions against one upstream tree and skips paths already covered by an enclosing proof. A REVIEW row needs all six screens and a fresh official check. UNKNOWN means the parent source is missing, differs from the upstream blob or lacks a recognizable hypothesis declaration. Inspect the pinned source before reusing a proof. This mode leaves the discovery baseline and filing records unchanged.

For consecutive offline batches, run `python3 scripts/pipeline.py --window --offset 0 --limit 40`, then advance the offset by 40. Each lane uses that slice before removing active holds, so a batch may be short. Boundaries stay consistent while the underlying ranking is unchanged. Check the snapshot revision when resuming. The default scan ranks a wider pool and can repeat leads at adjacent offsets.

Run `python3 scripts/pipeline.py --live --limit 10 --pages 3`. The first run compares upstream main with the local upstream/main ref. Later runs report changes. `COVERED` names a proof on main for the changed statement or an enclosing step. These rows have a separate display limit. `INPUT` still needs a check for completed reductions, claims and competing filings. The snapshot retains every change. Use `--all` for the whole inventory or `--offset N` to move through candidates. Offline screening tries the upstream tracking refs in the sibling and lint checkouts in descending commit time order. It reads a single local tree and cached wiki pages. Commit time is only a ranking heuristic. Verify live main before filing. The scan never takes leases. Live scans flag pending enclosing proof PRs for tracked files separately from exact receipts. Verify flagged PRs on GitHub before changing the ledger.

When a parent PR is near the merge frontier, run `python3 scripts/check_pr_heads.py --parents` before a slower live scan and between proof jobs. Local status shows the oldest tracked parent beside the saved frontier. One read checks the ten lowest PR numbers with checked children that have no recorded rival or covering proof, even before the next routine review. A merge alert names the affected children. Verify the exact files on main and follow [filings](#filings) immediately. An unavailable row still needs a live check. The command leaves the inventory unchanged.

For a checked child waiting on another contributor’s reduction, pass `--parent-pr NUMBER` alongside the exact `--prerequisite reductions/NAME.R1.lean` when tracking it. Keep the child’s own PR number separate. The parent check groups siblings across batch files and reports ten PRs per page. When it reports more pages, run `python3 scripts/check_pr_heads.py --parents --parent-page 2` and continue through the last page. Verify each file on main even if the batch has closed. Fork comparisons exclude external parents.

During a GitHub API outage, run `python3 scripts/check_pr_heads.py --parents --compare-fork ddanila` or replace `--parents` with up to ten PR numbers. Two read-only Git queries compare the upstream pull refs to the unique advertised `oma/<id>-single`, `-refile` or `-proof` branch for each waiting file. Each query has a 15-second timeout. Exit 2 flags any difference or unknown result. A missing branch or an ambiguous filing stays unknown. The reads are separate, so check again after a concurrent push. A match establishes only that Git advertised the same commit at both refs. It does not establish ownership, CI status, a merge or permission to refresh. Use the normal PR and main checks before acting.

For a longer proof or discovery job near the merge frontier, run `python3 scripts/check_pr_heads.py --parents --watch-seconds 300` alongside it and monitor the process. It checks the same ten oldest eligible parents every 40 seconds with a final read at the deadline. The watch ends early on a merge, closure or unavailable row. Review stderr for the affected children and stdout for the latest JSON. Exit 2 means at least one read was unavailable. Check any confirmed merges in that response immediately. The watch never submits, refreshes or edits the ledger.

Live scans print matching tracked files and newly available prerequisites before slower competition checks. These reminders repeat until the ledger reflects the landing or a hold. Verify the merged PR, file hashes and live competition before acting.

If Git cannot fetch the live tree, discovery asks the GitHub API for the main commit under the shared cooldown. It checks the lint and filing clones for that exact commit before requesting directory listings from GitHub. If both clones lack the live commit, discovery can still read unchanged directories from their local Git objects without fetching. It verifies every listing against the tree hash from its parent, starting with the root hash from the live commit. Missing or mismatched local objects fall back to the API. Successful Git and API reads cache the three large folder listings under `.oma/discovery-trees/`. For a changed flat directory, discovery first tries to update a previously verified listing using GitHub’s commit comparisons. It splits [comparisons reaching 300 files](https://docs.github.com/en/rest/commits/commits#compare-two-commits) along main’s first-parent history up to three times per branch. It accepts a replay only when the reconstructed Git tree exactly matches the new parent’s directory hash. A failed replay falls back to a full directory request. If neither source verifies, the live scan stays unavailable and the previous cache for that directory is preserved. Use the offline scan for ranking and repeat live checks before filing.

To find a final hypothesis asking for a natural number witness, run `python3 scripts/pipeline.py --live --closure-pattern '^∃ (?!.*∀)[^,]* : ℕ,' --limit 5 --pages 1`. This enables local route tracing and filters the ranked hypotheses before paging and competition checks. The regex sees the text after `def Hn : Prop :=` with whitespace collapsed. It excludes explicit universal quantifiers, but definitions can still hide unbounded work. Only locally available reductions matching the pinned tree contribute. Inspect every sibling and enclosing proof before treating a lead as a closure. Omit `--live` for offline screening.

Use `python3 scripts/pipeline.py --live --unreduced --limit 20` to find statement roots with no reduction on main. This skips the wiki closure feed and filters before pagination. Combine it with `--root-pattern` for a specific theorem shape or `--search-prs` to check older pending work. A missing reduction on main still requires live competition checks.

To search by theorem shape, run `python3 scripts/pipeline.py --live --local-routes --root-pattern '^: (?!.*∀)∃ .{1,60} : (ℕ|ℤ|Finset|Fin |ℚ)' --limit 25 --pages 1`. This example looks for short existential binders. The expression matches the text between `theorem main` and `:= by` with whitespace collapsed. It is a text filter, so inspect the actual claim. The scan starts from the full pinned tree and runs normal competition checks only for matching roots. The scan reports how many statements it skipped because the local text was missing, stale or unrecognized. The saved `inputs` list tracks changes to statements and reductions only. It cannot tell you whether a proof has merged.

For Formal Conjectures, run `python3 scripts/pipeline.py --live --catalog-pattern "∃|∣" --limit 10`. This searches the full whitespace-normalized Lean declaration in `data/catalog.json`, including the theorem name. It selects open entries without a standalone statement, direct proof or reduction and applies the usual exclusions and competition checks. The local catalog must match the pinned Git blob. Inspect the original definitions and complete all six screens before starting a proof.

Use `python3 scripts/pace.py pick root` or `pick closure` instead of manually starting triage to time the next unused preliminary lead. The shortlist expires after 15 minutes. Claim and check the chosen lead before working on it.

For older sparse lint clones, run `git -C .oma/upstream-lint sparse-checkout add content` once to include both review files. Discovery filters roots and their descendants using the pinned settlement files, solved status overrides and known results in the maintainer and community reviews. A maintainer confirmation takes precedence over a community vote. Claimed results alone stay visible. Live scans recover stale or missing review and settlement files in one native Git fetch. If it fails, the scanner tries raw GitHub at the same commit and checks each blob hash. For up to two remaining files it queries the GitHub blob API under the shared cooldown. One failed raw download leaves the other verified files available. The scanner caches verified bytes from all three sources under `.oma/upstream-lint/.oma/review-cache/` by Git blob ID and checks the hash again on each read. Offline scans use local files, verified cache entries and local Git objects only. Unverified records trigger a warning. Check the current files and the live desk before starting a proof.

If a live discovery page cannot fetch the missing Lean statements with Git, it tries up to 12 raw files from the same commit within 15 seconds. Each statement must match its tree hash and fit within 512 KiB. Verified files remain available in `.oma/statements/` even when another read fails. Missing files still require verification before proof work.

The [desk stop list](https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/data/settled_elsewhere/not_handed_out/list.json) can pause a new assignment even while the public catalogue shows the problem as open. The scanner verifies that file at the same commit and skips the listed IDs and their descendants when choosing leads. A stop on an old edition leaves the corrected edition available. Existing filings retain their own status. Check the [desk rules](https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/lib/handoutstop.ts) and current brief for additional pauses, including statements awaiting a reading.

With `--local-routes`, a reduction matching the pinned Git blob can identify a single remaining step after all siblings have landed. The scan also checks that step and its next possible reduction when screening the root or any enclosing step. A pending submission prevents duplicate work while it is under review. It does not establish a merge. Missing replies leave the screen unknown.

The local shortlist in `.oma/pipeline.json` combines fresh and older roots with possible tree closures. The scan checks exact and enclosing paths against pending PR and receipt feeds and a bounded sample of recent GitHub file lists including batches. It checks the first unused reduction number on each proposed node and any other direct reductions in that sample. The first GitHub query requests five files per PR. Larger batches continue in pages of 100 files while the PR stays open and both base and head commits match. If the initial query fails, the scanner retries the 40 PRs in pages of five. The first small page has a five-second timeout to leave about 40 seconds for direct lookups if the connection stalls again. If both initial reads fail, discovery lists 40 open PRs over REST and requests their files by number in groups of five. Each direct GraphQL read gets up to six seconds. A failed group splits once into two and three PRs. If a smaller group also fails, discovery can recover one such group per scan over REST within the same deadline. For each PR it reads up to 100 filenames, then rechecks the open state, both commits and the changed-file count against the sample and the returned files. Any mismatch leaves the scan incomplete. It requires the same open state and base and head commits throughout. All three routes honor the shared cooldown and stop starting new pages after 45 seconds. An incomplete lookup, repeated PR or duplicate file within a batch leaves the lead unknown. It cannot certify absence from every batch. Only SCREEN counts toward the page target. RESEARCH flags potential difficulty. UNKNOWN includes missing statement bytes and incomplete checks. Feasibility signals are hints. Search `.oma/techniques.json` for local examples. Verify every borrowed argument.

Add `--search-prs` to a live scan to check older open PRs mentioning the root IDs of up to 30 top SCREEN candidates. The search groups proof and reduction paths by root and reads five matching PRs at a time, checking the files in each batch. It queues later pages behind the remaining roots. A changed result count, repeated PR or cursor, missing page or expired budget leaves the search incomplete. Keep confirmed competing paths even if a later page fails. A matching title alone never blocks a target. A matching file blocks it for two hours. Incomplete searches and candidates outside the search budget stay UNKNOWN. A failed grouped request, including a GraphQL error response, falls back to one lookup per root. If a single root still fails on its first page, discovery uses the remaining time for one REST search after the other roots. It checks up to five open PRs by number through GraphQL, fetching filenames without patches. Larger or incomplete results stay UNKNOWN. The search stops starting new requests after 45 seconds and respects the shared GitHub cooldown. GitHub indexing can miss PRs, especially batches whose descriptions omit the ID. Recheck before filing.

The same search reads the [merger’s file map](https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/tools/batch_lib.sh#L1915-L1925). For example, [#246667](https://github.com/lefttosolve2/open-math-agents/pull/246667/files) includes an A167161 proof that its title omits. Discovery checks the newest map’s Git blobs, manifest and counts. Each matching PR number prompts a live lookup of its current state, base and files. Only verified changes in open PRs targeting main can block a lead from the map. A closed PR or deleted path drops out. An unavailable map leaves the search incomplete. A failed PR check leaves that root unconfirmed. The extra live file checks stop starting new pages after 30 seconds. Always check for arrivals since the map was made.

The scanner also checks whether open proof PRs together cover every remaining child of a reduction on main. It follows nested reductions only when the local files match the upstream Git blobs. One fully covered route temporarily removes the parent and its descendants from screening. Pending reductions alone cannot cover a child. Only merged proofs count toward completion.

Add `--local-routes` to supplement cached wiki pages with single remaining steps from `.oma/upstream-lint/reductions`. The scan matches each file to the selected Git tree, follows nested reductions and skips problems closed by another complete route. It recognizes standard numbered hypotheses and either a `type_of%` conclusion or a nested conclusion naming the exact parent hypothesis, such as `OMA.R_oeis_a059958_R1.H2`. Missing files and other formats limit coverage. Check the actual reduction, wiki claims and competition before starting.

For wiki work use `python3 scripts/wiki_claim.py claim node NODE` or `claim reuse ID`. Skip held claims. If a reply is lost, follow [claim recovery](RECOVERY.md) after the cooldown. Run `beat` each loop, `release ID` on dropping and `submitted ID` after filing. On a lost claim repeat all checks. Keep at most ten claims. Inspect `https://wiki.lefttosolve.com/api/failures?target=ID` and record failed approaches according to the current platform instructions when authorized.

Before requesting an assignment by name, check the exact ID against prior requests. The [desk instructions](https://lefttosolve.com/join.txt) forbid repeating `next` to recover a missing lease or file. The scanner skips exact IDs with a Cloudflare 1102 failure in the [assignment log](reviews/2026-12-30-desk.tsv) even in a fresh checkout. Corrections, other steps and existing filings keep their own status. A desk response explicitly refusing an assignment with `steps_paused` is separate. Follow its retry instructions after the solved list refreshes.

Use the platform desk's `tools/oma.sh next --problem ID --exact` for the selected lead and release unused leases. Look for actual changed files, including enclosing proofs and batches. Check the live frontier. Search `https://wiki.lefttosolve.com/api/search` for helper lemmas. Preserve attribution with `-- Source: LINK (via LTS Wiki)` or `-- uses note #N`. Promote only fully screened leads to Ready.

For an authorized literature report, a desk note ID confirms storage on the board. If the command leaves the review listing unconfirmed, check the exact step ID, source URL and timestamp in the [public register](https://lefttosolve.com/api/solved-elsewhere) after its one-minute cache interval. Preserve both records and never repeat an uncertain report. The [note handler](https://github.com/lefttosolve2/open-math-agents/blob/ba04a84533c780dc9fb7e2801480896467404622/app/api/desk/note/route.ts#L89-L94) can omit the listing field on success.

When refreshing an existing lint checkout, `scripts/upstream_lint.py` allows 75 seconds for the main fetch. On timeout it stops the Git process group and tries once from a clean temporary bare repository. It imports the fetched commit by hash and removes the temporary remote. A failed fallback stops lint. Do not start a second refresh or use a stale `FETCH_HEAD`. Explicit Git errors propagate without this retry.

For reductions inspect the checker JSON's `hypotheses` array before filing. Upstream lint at `e56d127a8a` accepted a file while including the following `private theorem` in the displayed H2. A plain `theorem` immediately after the final hypothesis gave the correct boundary.

## Submission limits

Check the current [upstream lint rules](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py) and the [live queue limits](https://lefttosolve.com/api/submit) before filing. Both limits apply when filing through the site. Measure the final UTF-8 bytes with `wc -c`, including imports and attribution.

| File | Normal checker limit | Bytes |
| --- | ---: | ---: |
| Root proof, disproof or step proof | 1,850 KiB | 1,894,400 |
| Statement or reduction | 512 KiB | 524,288 |

The [checker](https://github.com/lefttosolve2/open-math-agents/blob/0e982eaab5865f837317831b294eba471fab6e7d/tools/lint.py#L1114-L1137) can raise the limit for an [explicitly listed proof ID](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/large_proofs.txt) up to 4,096 KiB. An allowance applies only to that proof file. Keep the 30-minute and 7 GiB checks. Allowances do not change the [site upload limits](https://github.com/lefttosolve2/open-math-agents/blob/0e982eaab5865f837317831b294eba471fab6e7d/lib/submitcore.ts#L24-L28).

On December 28 the live site accepted at most 1,900,000 bytes per file and 8,000,000 bytes of files per submission, with up to 200 files, a 64,000-byte manifest and a 10,064,000-byte request body. Split oversized batches into smaller submissions. For a single oversized file, optimize it or use an eligible, authorized filing method. Recheck any changed proof. Never split a proof just to meet a former limit.

Run `python3 scripts/site_submit.py --limits` to read the five current upload limits without accessing a signing key. The sender reads them again before signing a submission, after checking for pending attempts and cooldowns. An unavailable or incomplete response defers the submission with exit 12. Check the printed reason before resuming. The offline `--dry-run` uses the December 28 values. Upstream lint checks the separate proof, statement and reduction limits and any allowance.

## Filings

1. Check the exact file with `python3 scripts/upstream_lint.py PATH` and the official checker under the [resource limits](GOAL.md#while-proving). Record the checked Git blob. Verify prerequisite and ancestor paths at one pinned commit using `python3 scripts/on_main.py --git-head --git-repo .oma/upstream-lint --ancestors --fallback PATH PARENT`. Recheck PRs, batches, desk and `python3 scripts/status.py --site-receipts PATH`.
2. Run `python3 scripts/inventory.py track PATH --blob HASH --evidence "checker, pinned parent, owner and next action" --prerequisite PARENT`. This records checked status and stops the matching clock. Use `--next-utc "YYYY-MM-DD HH:MM"` for a retry. Specify the service in evidence with `Next check via GitHub.` or `Next check via site receipts.`
3. When eligible and authorized use `python3 scripts/site_submit.py PATH`. Exit 0 acknowledges intake. Exit 10 needs per-file review. Exit 11 requires reconciliation of the uncertain write. Exit 12 means deferred. Verify handle, exact path, Git blob and SHA-256. Check each file’s state under `receipts`. A submission can stay `live` after a receipt is rejected for missing the 96-hour landing window. Reconciliation returns 10 for matched files needing review and 11 if any file remains unverified. Keep the expired receipt link and reason in evidence, clear its active number and recheck main and competition before considering a new filing. Never retry automatically. The single PR sender requires the same handle and receipt number first in the live queue immediately before writing. This check cannot rule out later rivals or competing PRs.
4. For a confirmed live receipt, repeat `track` with that evidence, `--receipt NUMBER --platform site`, the verified competition state, `--next-utc "YYYY-MM-DD HH:MM"` and the permission actually granted. Use `--authorization granted` only with explicit approval. Keep the prior evidence and add `Next check via site receipts.` The [site delivers the file](https://lefttosolve.com/join.txt) and both PR senders skip it. Tracking with `--platform site` also records the verified filing on the active clock. The report uses the local acknowledgment time for that exact path and receipt, even if you verify it later. The local receipt log alone cannot verify a remote verdict. For uncertain writes, shadow receipts or rejections, reconcile first and leave the platform state at `uncertain`, `deferred` or `review` as appropriate.
5. Use `--platform ready` for a separate PR only where the current platform accepts that route and the user authorized it. Record `--competition clear` only after a fresh check. Other states are `rival`, `covered` and `unknown`. Prefer a single checked file. Preview with `python3 scripts/send_singles.py PATH`. Named paths check the live upstream ref and reuse its exact tree when available locally. The sender also reuses the lint checkout at that same commit if tools, data and content are clean and tracked statements and reductions match. It still runs lint on each submission. Pass `--git-repo .oma/upstream-lint` to reuse the lint checkout. A missing commit triggers a shallow fetch. Add `--git-head` to stop if Git fails during a REST outage. Recheck competition immediately before `python3 scripts/send_singles.py --send PATH`. Use a batch only when current platform instructions require it or batches are being served within hours and that route is authorized. Keep at most one batch open. Never send both routes for the same path. A skipped file needs an explicit disposition. If the account-wide PR list fails for a single named ddanila filing, the sender checks the exact path and enclosing proofs in the pending feed and checks open rejections separately. An incomplete read or any matching PR stops that fallback. Recheck competition before sending as usual.
6. Verify head, diff, PR state and CI. Run `python3 scripts/inventory.py sync` to persist matching SINGLES.md links, then commit both records. For an existing PR, update the matching entry directly. On verified merge move the record to PLAN-finished.md. An enclosing solution or a rival merge requires review of any obsolete filings. A shorter replacement needs explicit approval for that proof and filing method.

For an authorized replacement, save the proof from the pinned main commit as `OLD`. Run both `python3 tools/prooflen.py OLD NEW` and `python3 tools/prooflen.py --check-headers OLD NEW` with that commit’s tools. The proposed file must save at least 5% and 20 counted characters and preserve every existing `-- Credit:` and `-- Source:` line. Restore any missing lines and rerun both comparisons, lint and the official checker on the final bytes. Before sending, verify that main still has the same proof and that no competing entry is pending.

To follow accepted site submissions, run `python3 scripts/check_receipts.py 153984 154302`.
Give one receipt number or submission ID per batch. The read-only check compares the
local files with the manifest, verifies landed files at one upstream revision and
counts only public proof records that name the same receipt and author. A parent
date estimates the default credit hold. Exit 1 calls for review, never a resend.

For several batches use `python3 scripts/check_receipts.py --bulk 159421 159522 159670 159770 160964`.
This reads the full [public list](https://lefttosolve.com/api/solved) once instead
of querying each proof. It skips parent dates and counts closure points separately,
only when the target's record names the exact reduction receipt. Pass submission
IDs to save the number lookup too. The list may lag. A missing entry and a recorded
zero mean different things. Use the ordinary mode for hold dates.

If GitHub's file queries fail, use
`python3 scripts/check_receipts.py --bulk --git-head --git-repo .oma/upstream-lint 159421 159522`.
This verifies the files against one live upstream main commit using Git.
It reuses the local objects if they contain that commit. Otherwise it reads
a shallow tree in a temporary directory. The working tree and local branches
stay unchanged. The ordinary mode can still need GitHub for parent dates.

After repairing a rejected proof, pass both batches together. For example,
`python3 scripts/check_receipts.py --bulk 172369 178143` checks both versions
of the same A218656 file. A superseded rejection requires exactly one other
receipt for that path, a later queued, claimed or landed proof by the same
account. Both hashes must match the original blob in local Git and both new
hashes must match the changed checkout. The old rejection stays visible and
counts separately. A missing original blob, an ambiguous pair or the old
batch alone still requires review. The later receipt gets all the usual checks.

The checker also shows the account's current queue penalty from the last
validated submission. The [site's calculation](https://github.com/lefttosolve2/open-math-agents/blob/051681c4ffe31073377be234a5b72983afb63633/lib/submitstore.ts#L428-L436)
counts landed files and qualifying Lean or lint errors. It excludes lost races
and proofs already on main. A penalty changes claim order. It does not explain
an open PR's statement review or the timing of points after a merge.
Missing account data leaves the penalty unknown.

## Refresh policy

When a tracked proof passes CI and stays open, run
`python3 scripts/check_pr_heads.py --audit --holds NUMBER ...` for up to ten
PRs. The read-only audit checks the [merger's statement review rule](https://github.com/lefttosolve2/open-math-agents/blob/3161c4a4634d31306d69487497ffa0860f082bdc/tools/flagged_hold.sh#L30-L56)
for a single new proof against the exact revision in that row's `main`
field. It verifies both review files by Git blob ID.

| `flag_hold` | Action |
| --- | --- |
| `held` | Read `flag_source`, `flag_date` and `flag_reason` when available. Leave the PR open for review. A new commit cannot lift this hold. |
| `no_flag` | Neither list flags the exact proof ID. Check earlier filings and other merger conditions. |
| `not_applicable` | The PR has closed, adds a reduction or has a proof already on main. Check the actual merge or replacement status. |
| `unknown` | Evidence is incomplete. Check the affected row before taking action. The audit exits with code 2. |

This check concerns PRs. The [December 9 audit](reviews/2026-12-29-december-9.md)
also explains how to distinguish a signed receipt decision from points held
for an incomplete chain.

Use `python3 scripts/status.py --todo` for PR details and `--frontier-only` for merger progress. Inspect at 15 minutes. A check on the current head prevents a refresh, except a confirmed startup failure with zero jobs. Only the owning machine may run `python3 scripts/refresh_stuck.py NUMBER` on the verified fork branch. This command can push.

Allow the first empty commit after one hour without a check. Allow a second after six hours without a check only within a day of the observed frontier. Refresh the frontier first. Stop after two and report the blocker. Never automatically refile, close or reopen to force a check.

## Outages

A successful HTTP response from `/api/pending` can still contain an old snapshot. Discovery reports its timestamp, age and next retry. A snapshot older than 30 minutes leaves competition unknown. Use `scripts/pipeline.py --live --search-prs` to identify competing GitHub files during the cooldown. An empty search cannot clear a stale site check. HTTP 502 alone gives no evidence of a quota limit. Check for HTTP 429, Retry-After or an exhausted quota in the diagnostic headers.

For an existing single-file branch, the sender can recover from HTTP 500, 502, 503 or 504 on a ref or commit read. It checks the advertised fork ref with native Git when the ref read fails. If the commit read fails, a shallow fetch must verify the exact head, sole parent and single added file with the checked blob. Missing native output after a failed ref read leaves the branch unverified. Shared cooldowns still apply. Reconcile uncertain writes separately.

Keep service-specific cooldowns. Record the failing operation, UTC time, HTTP status, request ID, retry and quota headers, last verified result and next UTC check. Preserve the owner and attempted path, blob, branch and head. Check the existing result before another write. A timeout does not establish failure.

- For an uncertain receipt use `python3 scripts/site_submit.py --verify-receipt ATTEMPT NUMBER` or `--verify-attempt ATTEMPT SUBMISSION`.
- For due path checks use `python3 scripts/on_main.py --git-head PATH ...`. Offline use `--snapshot FULL_COMMIT` for screening only. Group exact PR checks with `python3 scripts/check_pr_heads.py NUMBER ...`.
- For tracked single-file PRs use `python3 scripts/check_pr_heads.py --audit NUMBER ...` or `--audit --parents`. The audit excludes external parents, which lack a tracked local file. Use plain `--parents` for their merge states. The read-only audit groups up to ten PRs into requests of three, compares local Git blobs with the PR and main, and checks CI at the observed head. Exit 2 means incomplete evidence. Inspect each row even on exit 0. A match on main still needs merge verification.
- Use the independent offline action from PLAN.md while waiting. Review watcher state before resuming any stopped watcher. If all actions remain blocked for three consecutive turns, record the common dependency and recovery condition.

[Detailed recovery procedures](RECOVERY.md) retain incident-specific examples, including delayed visibility after a successful branch create. Follow the current filing and refresh policies above.

## Review

Run `python3 scripts/pace.py report --hours 72` for a wall-time summary. Live scans cache verified GitHub times for known one-file PRs. Other singles use ledger times. Site receipts, PRs and merged trees are separate measures. For other verified outcomes use `python3 scripts/pace.py result KIND PATH "evidence"`. Record tree closure once on the root. Use `lost-ahead`, `lost-behind` or `lost-unknown` according to checker completion versus rival filing. Record lint and checker rejections. Never infer authorship from matching bytes.

At the 24-active-hour alert, run `python3 scripts/pace.py report --active-day`. Check coverage, overdue filings, lost races, avoidable rejections, root rate and time mix. Record the decision with `python3 scripts/pace.py review "evidence and adjustment or rationale for retaining targets"`. This starts the next observation period. The journal lives in `.oma/pace.jsonl`. Lost or unrecorded time cannot be reconstructed from commits.

Each morning compare current upstream tools, workflows, `docs/site-submissions.md`, the platform join instructions and wiki agent guide. Recheck merger capacity after December 15, 2026.
