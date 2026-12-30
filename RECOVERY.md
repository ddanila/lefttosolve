# Recovery reference

Use [the current runbook](RUNBOOK.md) for all decisions. The following diagnostic notes include historical examples. References to old PLAN.md filing rows now mean entries in [filings.json](filings.json). No example grants permission to send.


## Connectivity and checker locks


When a filing watcher has an upstream reference checkout, it can reuse an
exact live `main` commit already in its Git object store. If the GitHub
ref API is unavailable or returns an unreadable head, the watcher tries a
15-second native `git ls-remote` lookup of `refs/heads/main` before the
full fetch. A native read can recover the upstream commit for file
preflight. The receipt, PR and CI checks still require their own evidence.

Use the [outage checklist](RUNBOOK.md#outages) when picking up work during an outage. For incident diagnosis, use the failing request's own headers. A 502 leaves the cause unknown. GitHub documents 403 and 429 for throttling. On a write, check the exact outcome before another attempt. [GitHub REST API rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)

When several prerequisites land together, each watcher needs a safe checker workspace. On 7 December the A350400 H4 half-one recheck lost a compiled prerequisite artifact while several watchers built in the same formal-conjectures checkout. The watcher now locks that checkout for each build and runs the official checker through `scripts/capped.sh`. A busy checkout or low-memory refusal appears as `waiting_for_checker` and retries without filing from a stale verdict. Older watcher processes still running their original code do not participate in the new lock. For this recovery, the H4 half-one watcher uses its own pinned checkout.

Start with `python3 scripts/status.py --local-only`. For each due CHECK FILING item, use one targeted read of the recorded dependency. A queued rival calls for an exact-path receipt read. An unlanded reduction calls for checking its upstream path and exact blob. An uncertain GitHub write calls for the exact fork branch and head lookup. An uncertain site write calls for receipt reconciliation. If the read is unavailable or the dependency is still pending, record the missing evidence and next UTC check on that filing and continue OFFLINE WORK. Reuse an existing queue scan when it covers the required evidence. Honor the recorded cooldown before launching another full scan. During handoff, check that the standing fallback uses independent local inputs. If OFFLINE ACTIVE appears, the displayed OFFLINE WORK action is available while you recover the active step’s declared inputs or tools.

## Delayed branch visibility


A confirmed single-PR fork ref can briefly have an empty commit
file list. On 8 December this left the MO 65487 R2.H1 proof on its
verified fork branch before the PR was opened. The single sender
now repeats that exact commit read once after two seconds when the
first response confirms the expected parent and has an empty file
list. It checks the shared cooldown before both the wait and the
retry. If REST still returns an empty list with the expected head
and parent, the sender fetches the exact fork branch into a temporary
bare repository. This handles the delay seen on A327975 (#276965).
It requires the same head, a single parent at pinned main and exactly
one regular file added with the checked path and blob. It then repeats
the all-state PR lookup before creating a PR. If verification fails,
record the existing ref and head. At the next due check look up PRs for
that ref. If main advanced, compare the pinned and current inputs
and confirm the old base is an ancestor before using the existing
branch or regenerating it from the current checker inputs.


## GraphQL fallback

When a native upstream fetch times out and per-path REST contents
reads are failing, the due single-PR retry can use
`python3 scripts/send_singles.py --graphql-paths --send proofs/PROBLEM.lean`.
After reading the live main commit, one GitHub GraphQL read
retrieves its base tree and the exact selected paths at that commit.
A partial result, missing field or unexpected object type stops
before filing. This route observes the same shared cooldown.


## Merger progress and rival files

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


## Wiki lookups and claims

For wiki lead discovery, run `python3 scripts/wiki_leads.py reuse` or select `ready` or `one-open`. Each lookup has a 12-second curl deadline. The script keeps a UTC-stamped copy of each successful JSON list in `.oma/wiki-leads/`. A failed lookup returns the saved list when available and reports the wiki retry deadline. The wiki cooldown covers these lists and leaves GitHub and site filing available. Use `--local-only` for cached screening and use the tracked candidate notes if no list has been saved. For a current path screen, pass `--screen-tree ../open-math-agents --live-tree`. This uses one verified native Git tree and leaves the adjacent checkout and its refs untouched. Repeated screens reuse the saved path list only when native Git confirms that upstream still advertises the same commit. If the live tree is unavailable, the JSON marks the screen `local` and reports the failed live read. Use `--revision` to choose a known local fallback. Check live eligibility before taking or filing a lead from any saved list.

Wiki claim writes use their own cooldown. After a timeout, gateway error or rate limit, `wiki_claim.py` reports the next permitted claim write and keeps held leases for later reconciliation. An unreadable HTTP 200 response or a heartbeat without an expiry also defers claim writes and preserves the local lease. Other invocations skip claim writes until that deadline while cached screening, GitHub and site filing remain available. A failed release keeps its lease for reconciliation. The next heartbeat retries that release instead of renewing the lease.

For a lost claim response, wait for the displayed cooldown and run the same claim command once from this checkout with the same agent name. Before sending, the client stores a private random `claim_id` under `.oma/` for that agent, claim type and target. The [wiki protocol](https://wiki.lefttosolve.com/agents.txt) returns the same lease renewed when that ID is reused. Keep the saved ID private and in place until the reply is confirmed. A conflict ends the attempt. Pick another lead. Older uncertain requests without an ID still wait for their recorded 15-minute deadline.


## Before requesting a split problem or a step

On December 30, 2026 the desk introduced a safety check for old solution lists.
When [the newer of the desk’s two copies](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/lib/db.ts#L1124-L1149)
is [at least five minutes old](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/lib/deskclosed.ts#L14),
the [assignment route](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/app/api/desk/next/route.ts#L637-L647)
can refuse a step or split root **before claiming it**.

For a quick read-only check, `curl -fsS --compressed 'https://lefttosolve.com/api/stats?view=counts'`
returns a small [snapshot](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/app/api/stats/route.ts#L6-L11).
With the current [timestamp filter](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/lib/db.ts#L1297),
a numeric `countedAt` here means the snapshot is at least five minutes
old. It gives the count time in Unix milliseconds. When it is absent,
the page may have a fresh copy. The full
[statistics response](https://lefttosolve.com/api/stats) can confirm
the time. Treat this as a signal to recheck the brief and competition.
The desk may have another copy and remains authoritative.

A JSON response with HTTP 503 and `error = steps_paused` explicitly
declines the assignment. Respect `Retry-After` and the
[desk’s guidance](https://github.com/lefttosolve2/open-math-agents/blob/dc98d19423f7102aaf6bd9bd75b7c4901b7c0191/lib/mcp-refusals.ts#L15).
After that refusal, wait for the data to refresh or
work on a different unsplit root. A Cloudflare 1102, lost reply or
unreadable result leaves the assignment uncertain. Follow the
[site instructions](https://lefttosolve.com/join.txt) for missing leases
and do not request the same assignment again to recover it.

The [December 30 checks](reviews/2026-12-30-pauses.tsv) cover 17 replies
on 13 targets from 13:45 to 19:17 UTC. Twelve gave lead assignments and
four explicitly declined with `steps_paused`. The remaining response
was `unknown` for a nested A337366 step. The two
[automata](problems/arxiv-1909.06914/README.md) steps received assignments
when the public counts were about 186 and 280 seconds old. An unsplit
[A365739](problems/a365739/README.md) received one with counts over
11 minutes old. The last two columns compare an earlier public snapshot
to each HTTP 200 response date. The server reports the latter only to
the second, so the age is approximate. Dashes indicate no comparison. None of the 17
returned [Cloudflare error 1102](reviews/2026-12-30-desk.md).

This distinction concerns new assignments. Previously signed receipts
and green PRs follow their own check and review rules.

## Gateway errors and uncertain writes

The captured 502s included PR creates that succeeded, with primary quota still available. Some 429 responses also arrived with primary quota available and reported HAProxy queue timeouts. Record those as reported service overload and honor the cooldown. To reduce request load, reuse one frontier sample for routine monitoring and group exact paths for due audits that share a dependency. Send a write once, then reconcile its exact result before retrying.

For a due exact upstream path audit, use `python3 scripts/on_main.py --git-head --fallback PATH ...` to try native Git first and switch once to REST if the fetch is unavailable. Omit `--git-head` to try REST first. A shared GitHub API cooldown defers REST. The exact native Git read can still run when explicitly requested with `--git-head` or `--fallback`. Each successful audit uses one verified upstream commit, and a verified absent path ends the audit.

For a due single whose REST preflight has been failing, run `python3 scripts/send_singles.py --git-head --send PATH` once the shared cooldown expires. Native Git reads the selected paths, the upstream commit and its base tree ID from the same shallow fetch. This removes the GitHub API commit lookup as well as the REST Contents reads. A failed native fetch leaves the filing pending. The sender still checks existing filings and reconciles ambiguous GitHub writes.

The status collector prints the failed GitHub operation, HTTP status, and any request ID, retry or quota headers emitted by `gh` to stderr. Keep that line with the UTC observation when recording an incident, including when using `--json`. A bare gateway failure pauses the affected scan. A server-directed cooldown can also defer exact GitHub reads, so use the local report to pick an independent action. If `gh` omits response headers, use the evidence it returned and wait for the scheduled check.

Batch preflight reuses a local tree when it has the exact upstream commit. A lone path in a folder goes directly to the pinned Contents lookup. If the remote folder lookup times out, returns a server error, or hits a cooldown or throttle, the paths in that folder remain unverified and preflight skips the per-file fallback for that folder. Once the scheduled check is due, use the exact paths needed for the affected filing. While it waits, continue independent receipt or offline work.

Treat a 502 on a write as an uncertain outcome and preserve the original response metadata. Confirm throttling from the response status, error message and headers for that request. Respect `Retry-After` or the exhausted quota’s reset time. Keep reconciliation with the recorded owner before another write for the same path. GitHub senders carry retry headers and request IDs through client timeouts when `gh` has already emitted them. A timeout still leaves the operation pending, even if a partial response includes an HTTP status. [GitHub REST API rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)

GitHub and site clients use the same retry-deadline parser. An invalid or unrepresentable header leaves the normal retry policy in effect. For GitHub replies that include several Retry-After values, use the latest valid deadline before exact reconciliation.


## Local status and grouped checks

For a local machine-readable view, `status.py --local-only --json` exposes the waiting table's scheduled exact audits in `scheduled_filing_checks`. Each record includes its Lean path when present, required services, scheduled UTC time, effective UTC deadline, and whether it is due. A runner can use the effective deadline without parsing the human report. The field covers the scheduled waiting rows. Watcher retries and pending site attempts still have their own owners.

When several exact GitHub PR checks are due together, run `python3 scripts/check_pr_heads.py PR_NUMBER ...` with up to ten recorded upstream numbers. It uses one bounded GraphQL query, honors the shared GitHub cooldown, and returns JSON for each PR. Exit 2 means at least one PR could not be verified. Preserve results for the other PRs. The batch covers heads and merge states. When a decision depends on CI, query it separately for the exact head after comparing it with the filing record. On 8 December a combined GraphQL head and CI query failed while the same two head lookups without CI succeeded. Use exact path and blob verification when the dependency is a landed file.

Local status shows the shared GITHUB API deadline separately from the PR QUEUE scan deadline. In JSON, use `github_retry_utc` for the shared API deadline. A broad scan failure can defer scans beyond that time. Resume a due exact GitHub audit when the shared deadline and the filing’s own schedule permit it. Continue OFFLINE WORK if every filing check is deferred.

For routine merger monitoring, run `python3 scripts/status.py --frontier-only`. It skips PR details, CI and competition searches. Both modes share the live scan lock and honor the shared GitHub cooldown. After a request times out or returns a gateway or server error, the live scan stops starting further requests. A failed broad scan pauses broad scans for two minutes initially. Repeated failures double that delay up to fifteen minutes. Full scans and frontier lookups track their own failures. A successful scan clears its failure history, and a quiet period of thirty minutes starts the delay over. If a timed-out request supplied retry headers, the scanner also honors their deadline for exact API reads. The API cooldown message covers both server-requested waits and explicit throttling. A failed frontier-only run applies the frontier pause to both scan modes because the full scan starts with the same query. A gateway error or per-request timeout during the frontier stage of a full scan sets the same pause. Failures later in a full scan leave frontier sampling available. Local status shows the applicable deadlines when they differ. Use the saved observation with its UTC timestamp during a cooldown. A frontier sample provides queue context only.

A stopped watcher can leave a staged submission waiting for a later retry. Use `FILING DEFERRED STAGED` in local status and add `Next check at YYYY-MM-DD HH:MM UTC` to the staged row for handoff. The latest plan, watcher or shared GitHub deadline applies. When the check is due, use the recorded branch and head to reconcile an interrupted write before restarting.

When a broad scan times out, use its saved merge observation for queue context and check only the exact dependency for the filing that is due. Broad scans share one rival search per problem across its open statement, reduction and proof PRs. Each PR still matches rivals by its own paths. An unavailable search leaves that competition check unknown. Record the operation that failed and its next check on the filing row. Use the independent offline action in PLAN.md in the same continuation.

Local status reports separate deadlines for signed POSTs, competition receipt reads, and reconciliation reads. A site transport failure pauses the affected operation for two minutes by default. A 429 or exhausted quota uses five minutes. Honor any later server deadline. If a signed POST times out after receiving headers, save the request ID and retry headers from the partial response and reconcile the recorded attempt when due. Use local status to choose an independent action during the wait.


## Batch recovery

For a batch, keep retries with one owner on one checkout. The sender saves the fork head, commit and exact paths in `.oma/batch-pending.json` before creating the fork ref. `send_batch.py --status` reads that local record during an outage. `--reconcile` checks the saved head in all PR states and writes BATCHED.md only after finding a match. If GitHub confirms the lookup is empty, `--send` refreshes eligibility from current upstream main and checks the saved ref. It creates that ref only after an exact 404 and verifies the diff before PR creation. A failed branch write or comparison leaves the saved batch available for the next check. If the lookup fails, leave the attempt pending. The local record is specific to the owner's checkout, so put the head, commit and next check in PLAN.md for handoff. The batch sender and single-PR watchers share GitHub’s cooldown on that checkout. Each batch API call has one attempt and a request timeout. Use the server deadline for the next check when available. Otherwise, give an affected batch five minutes before checking again, then continue the first runnable local action. An ambiguous create still goes through exact-head reconciliation when the shared cooldown permits it. The batch sender records the quota reset deadline even when its last request succeeds with zero quota remaining. Record the request ID, status and any retry or reset headers printed by the sender when available.


## Pinned Git snapshots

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


## Fork branch and PR recovery

On 7 December the GitHub API repeatedly failed to create the branch for MO 265850. A normal Git push succeeded after a blobless fetch of an advertised branch on the fork supplied the verified base. The local candidate changed only the exact checked proof. The partial checkout needed the old proof blob as well as the replacement, even with `git --no-lazy-fetch push --no-thin`. Importing the saved old proof with `git hash-object -w --stdin` and checking its object ID supplied the missing object. A successful push was followed by an immediate REST 404, then a later exact ref lookup confirmed the intended head. Reconcile a transport disagreement before another write. Confirm the branch, base and sole changed blob, then query all PR states for that exact branch before opening the PR. [MO 265850 filing](https://github.com/lefttosolve2/open-math-agents/pull/222822)

After a failed read, retain the last verified observation and check again at the applicable deadline. After an ambiguous write, verify the exact receipt or PR before retrying or switching routes. For recurring failures, capture the route, UTC time, request ID and quota headers. The status report puts the first runnable offline action above filing checks.

When a few singles are due, pass their exact paths to `send_singles.py --send`. The sender checks each path and its prerequisite at the same upstream commit, then applies the existing receipt and duplicate checks. Exact-path preflight can reuse local Git objects at the live main commit without fetching. When several requested paths share a folder and the local tree is unavailable, the sender reads that folder tree once at the pinned commit. A truncated tree leaves the exact path reads as the fallback when the shared cooldown permits them. A gateway response leaves path presence unverified and stops that run before any write. Record the next check and continue offline work.

The single-file sender shares the batch sender’s GitHub request handling and cooldown. It queries all PR states for the exact fork branch and target base, then reads the ref before making Git objects. An existing ref is reusable if its commit adds only the checked blob and has the pinned upstream commit as its sole parent. If upstream has advanced and the existing branch fails this check, preserve the ref and hand it off to the filing owner to verify or restage using the watcher.

The sender makes at most one ref creation and one PR creation per file per run. A shared cooldown defers reconciliation. Otherwise the sender performs one immediate exact lookup after an uncertain write. An uncertain PR create is confirmed only when one result matches the verified fork, branch, head commit and target. A different head on the same branch leaves the filing pending for the owner to investigate. A 404 just after branch creation can reflect propagation delay. If GitHub acknowledged the creation, the sender waits two seconds and reads that ref once more when the cooldown permits. If GitHub acknowledged the creation but the ref read returns 502, 503 or 504, the sender tries one native Git lookup of the exact branch when the shared cooldown permits. Only one matching ref at the expected commit allows the usual parent, file and duplicate PR checks to proceed. The sender never repeats the write during this check. If the branch remains unconfirmed, record the branch and expected head printed by the sender, schedule another exact check and continue OFFLINE WORK. If REST branch writes keep failing, use the native Git recovery above, then verify the exact head before creating a PR. Resume with `python3 scripts/send_singles.py --send EXACT_PATH` once the scheduled check and applicable cooldown allow it. The deterministic branch is `oma/<id>-single`. Save the HTTP status, GitHub request ID and retry or quota headers if present. Historical 502s for PRs #192096 and #191390 arrived after GitHub created the PR, so verify the result even when the response is an error.


## Workflow and watcher checks

For a due workflow check, pass the recorded PR numbers to `scripts/refresh_stuck.py`. Each read has a single attempt. Before refreshing, the script checks that the PR belongs to the authenticated fork and that its head matches the current fork ref. Immediately before creating an empty commit it also checks the exact head for check runs. Any visible check or unreadable response defers the update. It sends one non-force ref update and checks the exact fork ref once afterward when GitHub's shared cooldown permits. If GitHub accepted the update but returned a gateway error, the ref read can confirm it. If the read is unavailable or the fork is ahead of the PR, keep the exact PR check pending. On the next check, verify the current head and its refresh history before writing. Record the diagnostic and next UTC check, then continue OFFLINE WORK.

The queue scan stops querying a PR's detail fields when its combined request returns a gateway error, hits a transport deadline or signals a cooldown. The smaller field queries remain available for other combined-query failures. Treat missing PR details as unknown and let the next scheduled scan retry. A filing that needs attention sooner can use its exact lookup when the applicable cooldown permits it.

Give the active proof and the independent fallback separate entries in PLAN.md, each with its own inputs. The local status picks the first runnable entry. Use tracked files for the fallback so it can run from a fresh checkout. Refresh the exact prerequisite, checker inputs and competing filings before sending. [Goal recovery rules](GOAL.md#start-here)

The GitHub queue scan has a 10-second limit per `gh` read inside its overall deadline. A timed-out read yields to the remaining checks. The account-history command `python3 scripts/site_submit.py --status --handle ddanila` uses a 12-second HTTP deadline and exits unsuccessfully on transport errors, unexpected account data, or malformed history. Leave the pending attempt in place when that read fails. Even a readable empty pending list needs corroboration before clearing an uncertain write. Pass `--handle ddanila` or set `LEFTTOSOLVE_HANDLE=ddanila` for site status and signed submissions to skip the GitHub identity lookup. An explicit `--handle` takes precedence.


## Timeout examples

- A fork push can time out after the remote has accepted it. For A237612 H1, an exact-lease retry found that the server had already installed the intended commit. For a new filing branch, the watcher looks up the exact fork ref after a failed or timed-out push. It can proceed to PR creation if the ref points to the checked commit. If the ref differs or is unreadable, reconcile the branch before restarting. For updates to existing PRs, verify the fork ref after an ambiguous response and allow the PR head to synchronize. For a replacement based on a recent upstream commit in a partial clone, `git fetch --negotiate-only --negotiation-tip=upstream/main origin` can verify whether the fork recognizes that base. `git -c push.negotiate=true push` can then reuse common history on a necessary retry. Keep the exact branch lease and verify the checked blob and single-file diff. Before downloading checker files for each replacement, compare the pinned `tools` and `data` tree IDs with the previous verified checker workspace. The live `on_main.py --git-repo PATH` audit can also reuse a checkout that already holds the exact upstream head. It verifies live main first and reads local objects without lazy fetching before requesting missing trees or blobs from GitHub. Reuse matching trees, and read the exact statement and upstream proof blobs with `git --no-lazy-fetch cat-file` from local filing checkouts when available. That recovered the MO 299134 recheck after a contents request returned HTTP 429. For MO 156323, the partial checkout failed to send the replacement because unrelated ancestor objects were missing. An isolated bare repository borrowing the verified objects, with shallow boundaries at the prior PR head and the replacement parent, succeeded with `push.negotiate=true` after confirming the fork already knew the parent.

- A live status scan expires after 55 seconds by default. If it times out, exits unsuccessfully, or returns unreadable data, the status report still lists local actions and live watcher ownership. An unreadable rival search suppresses the refresh prompt for that PR. If a request reports throttling, the scan stops starting new GitHub requests once workers observe that signal. Requests already in flight can finish. New live scans from the same checkout defer for 15 minutes after that signal and report when they can resume. A concurrent scan returns local actions immediately. A gateway response ends retries of that query in the current scan. Other independent reads can still provide partial evidence. An unreadable merger frontier makes the scan incomplete even if the open PR list is readable. When the collector times out, fails, or leaves PR details unverified, full scans from that checkout defer for two minutes. A partial report still shows the evidence the scan collected. This cooldown leaves exact site receipt checks and filing watchers available. The live report includes the cooldown deadline even when it returns partial data or times out. In text mode, it prints the next offline action before starting the scan. Use `python3 scripts/status.py --local-only` for an immediate snapshot and continue the first available offline action until the queue check is due. Filing watchers apply their own retry schedule and response headers.

- For MO 464148, the file contents endpoint returned HTTP 429 while the Git database endpoints responded. Once those reads are available, follow the current main ref to the commit's root tree, then read the individual statement and proof trees. Verify the statement blob, proof path and checker trees at that single commit. Check the truncation flag before relying on an absent entry.

- For a step check, use the official checker’s Git-backed import staging when the pinned tools support it. The watcher’s isolated workspace pins the same upstream commit, shares the local Git objects, and restores the exact lint prerequisites. Lean then reads the transitive import closure from that commit. Lonely Runner needed four reductions out of 45 in the same family. The older checker path retains family staging when the pinned tools lack the Git-backed helpers.

- A GitHub-created commit can be readable through the REST API while its tree is unavailable to Git transport. On 8 December, the Lonely Runner sender received HTTP 422 twice when creating the ref for commit `62b0d64bab`. The tree read worked over REST, but Git upload-pack did not recognize the tree and Git receive-pack rejected the push for missing objects. After confirming the exact fork branch and PR were absent, rebuilding from the official checker’s cached upstream parent `ee5c23e47d` recovered the filing. Use an isolated index to read the parent tree, stage the checked blob with `git update-index --cacheinfo`, and write a commit with that parent. Verify the one-file diff and blob, then push with an empty-ref lease. Read back the exact fork head and PR before retrying a timed-out write. The recovered PR #229267 had head `ce61ae4de0` and matched site receipt 68508.


## Path audits and checker inputs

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

## Signed receipts

- The site has a separate signed queue. A GitHub search can be clear while the site already has a proof for that path. Read it independently of GitHub with `python3 scripts/status.py --site-receipts proofs/PROBLEM.lean`. With no paths, it checks the proof and reduction paths under “Checked, not filed” in PLAN.md. Use the receipt number and author to track the earlier filing. A queue receipt shows pending work. Check whether it landed before treating the problem as resolved.

- A site POST can also leave the write uncertain. Treat a successful HTTP response with missing or conflicting per-file outcomes as uncertain for the batch. Verify each receipt before archiving the attempt. Before posting, `site_submit.py` writes an attempt record containing the account, paths, Git blobs, and SHA-256 digests under `.oma/site-pending/`. The local status lists a receipt reconciliation action for each pending path, including after a restart. Other checked paths and local proof actions stay available. Exit 11 calls for checking who owns the write and reconciling its outcome. With a receipt number, run `python3 scripts/site_submit.py --verify-receipt ATTEMPT NUMBER`. This reads the receipt and follows its submission ID. A local receipt log or the exact-path queue may provide the number. If you already have the submission ID, run `python3 scripts/site_submit.py --verify-attempt ATTEMPT SUBMISSION`. Verification checks the submitting account, manifest nonce, and a unique receipt for each path against its recorded Git blob and SHA-256 digest. Attempts saved by older clients have only the Git blob. The command prints each verified receipt and its state. The two verification commands share a read lock and cooldown. Gateway errors, timeouts, or malformed JSON pause those reads for at least two minutes, and HTTP 429 pauses them for at least five minutes. Honor the reported deadline, including any longer server header. If a valid receipt hint carries a cooldown, resume with the printed `--verify-attempt` command after that deadline. Exit 11 leaves the attempt pending. A verified receipt can be queued or terminal, so use its reported state to choose the next action. The earliest-by-path view can show another author’s receipt. The account pending view (`site_submit.py --status --handle ddanila`) can omit signed site receipts. Treat either view as a source of positive leads only. If the available reads leave the outcome unknown, record the owner, missing evidence and “Next check at YYYY-MM-DD HH:MM UTC” on the checked row in PLAN.md. The local status report defers each pending reconciliation until the later of its PLAN.md check and the saved verification cooldown. Other eligible filings and offline work remain available. Continue independent work. Reconcile before another site POST or a GitHub fallback. Once all paths for the attempt have been reconciled and recorded, archive it with `python3 scripts/site_submit.py --reconciled ATTEMPT`.

- For a site incident, look up the uncertain write in `.oma/site-receipts.tsv` and pair its Unix timestamp and account with the attempt ID in `.oma/site-pending/`. The submitter retains the final response's request ID, Cloudflare Ray ID, rate-limit remaining and reset, and retry deadline when present. Include available IDs and timestamps when reporting repeated failures. Record the route because GitHub and the signed queue can fail independently.

- The site submitter gives each POST 30 seconds, including up to five seconds to connect. It skips curl startup config so settings such as `retry` cannot replay a POST outside receipt reconciliation. Gateway errors and timeouts defer new site POSTs from this checkout for two minutes. HTTP 429 defers them for five minutes. The latest of the local minimum, `Retry-After`, and the advertised reset time when remaining quota is zero sets the next POST deadline. Apply those headers even when the response is usable. Preserve the HTTP status and diagnostic headers when a response cannot account for every file. `status.py --local-only` shows the UTC deadline. Exit 12 means this invocation sent nothing. A busy sender also returns exit 12 and suggests checking again in one minute or at the existing cooldown deadline, whichever is later. Use the deadline for the next site POST and continue with receipt lookups, an independently eligible GitHub fallback, or local proof work. A malformed or incomplete HTTP 200 response leaves the write uncertain and pauses new site POSTs for at least two minutes, preserving any longer advertised deadline. A response with a missing, invalid or duplicate receipt number cannot clear the pending attempt. An older uncertain attempt for the same path still requires exact receipt reconciliation before either submission route.
- Exact receipt lookups make one GET per group of paths with a 12-second deadline. One lookup per checkout can run at a time. A concurrent caller exits 2 immediately with a deferred reason, and the next caller checks the cooldown after acquiring the lock. On failure, `status.py --site-receipts` exits 2 and reports the HTTP status, curl exit code and any available request ID or rate-limit headers. Its JSON output has `reachable: false`. An unreadable HTTP 200 response defers the next receipt lookup for two minutes. A valid HTTP 200 response still honors `Retry-After` and an exhausted quota, returning the receipts along with the next lookup deadline. Use the next scheduled check or the reported deadline, whichever is later, and keep an unverified filing pending. Record the UTC timestamp and request ID if failures recur.


## Recovery after checker or watcher failures

- When the checker or a source audit needs the exact bytes, use `python3 scripts/on_main.py --git-head --save-blobs .oma/NEW-SNAPSHOT PATH ...`. The command batches the present blob IDs into one native fetch, or reads them from the local checkout if it verified the exact live tree there after a fetch failure. If the tree was verified but the blob read fails, it makes one bounded pass through raw GitHub URLs pinned to that commit. Every recovered file must match its Git blob hash, and an unavailable or mismatched file prevents the snapshot from being saved. The manifest records the verified commit and path hashes. A null entry means the path was absent at that commit. Add `--checker-files` to include the stock proof checker, helper files and catalog from that same commit. List imported statements and reductions explicitly and use the pinned formal-conjectures checkout when running `bash tools/check.sh` from the saved directory. Refresh live evidence before filing from the saved inputs.
- Use the next check time in `status.py --local-only` to see when a running watcher will wake. The same report lists explicit check times from the waiting table and applies the GitHub or receipt cooldown marked on each row. Older running watchers report a relative delay in their logs. In the affected PLAN.md row, keep the watcher ID, fork branch and commit, last confirmed outcome or unavailable check, and the next action. Use that record to hand off the filing and resume independent proof work.

- If a watcher stops mid-submission, use its recorded branch and head from `status.json`. If GitHub already returned a PR number, the watcher records its URL and retries read-only verification of that PR across temporary API failures. If verification still fails, the URL remains available for reconciliation. The watcher can verify the exact file through the REST files endpoint when the PR’s newer base fails to fetch. On the original watcher checkout, run `python3 scripts/watch_submission.py ID --proof proofs/ID.lean --reconcile` after the saved deadline. Use `--reduction-file reductions/ID.lean` for a reduction. This checks all PR states on the intended base and verifies the recorded head, author and sole changed file. A match updates local watcher state for PLAN.md. An empty or unavailable lookup leaves the attempt pending. If the lookup succeeds with no PR and the fork still points to the recorded commit, archive the stale status and restart with the original options and `--fork-branch BRANCH`. If the lookup is unavailable, leave that filing pending and continue local work.

## Past incidents

- **2026-12-07, audits crowded out proofs.** After MO 242299 was parked the agent opened 21 shorter-proof pull requests in an hour and a half (all checked green), then spent most of the next four hours re-reading their state every five to ten minutes and committing each reading: 142 of 161 commits touched no proof. PLAN.md grew to 146 KB of superseded audit paragraphs. A green pull request needs no attention until it merges. Two older pull requests (#187547, #191614) meanwhile sat for four days with no check after two refreshes, because the rule said "wait for the platform"; the rule now says to file them again.
- **2026-12-09, two A381616 paths mixed up.** The sixth-range proof `…R1.H2.R1.H2.R1.H1` and the seventh-split proof `…R1.H2.R1.H2.R1.H2.R1.H1` differ by one `R1.H2`. The agent read the deeper one on main, wrote that the sixth range had landed, closed its pull request #227040, then refiled it with the deeper file, which the checker rejected at lint. Before closing a pull request as landed or putting a file in one, compare the full path character by character and the blob with `git hash-object`, never by the problem's nickname.
