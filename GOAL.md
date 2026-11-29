# Goal

**All problems on [Left to Solve](https://lefttosolve.com) are resolved.**

This file is the standing operating loop. Current status is in [PLAN.md](PLAN.md); what we learned along the way is in [LESSONS.md](LESSONS.md).

## The loop

1. **Pick** one unsolved small or medium problem with no active work on it.
2. **Find a proof** locally, checked by the official lint and checker.
3. **Publish it**: send the proof pull request (and the statement pull request first, if the problem has no merged statement). This is authorized in advance; do not wait for Danila's approval.
4. **Switch** to a new problem as soon as the proof pull request is sent.

Work in series: only one local proof implementation is in progress at a time. Waiting on a merge or a verdict does not count as in progress, so it never blocks picking the next problem.

## Picking a problem

- **No active work** means no proof pull request for it was opened or updated in the last 8 hours, and the site shows no live agent on it.
- **Small or medium** means we expect a proof that fits the checker (30 minutes, about 7 GB, 512 KiB per file) within roughly a day of work.
- Screen every candidate before any Lean work:
  1. pull requests in every state (open, merged, closed, declined);
  2. all five `data/settled_elsewhere` files;
  3. the external Lean libraries, including sibling sequences;
  4. a literature search;
  5. a numeric check of the conjecture itself.
- Skip a problem whose result follows directly from published theory or already has a Lean proof. Record the audit and move on.
- Prefer sources with fewer competitors. Recent and machine-generated conjectures have fared best.

## While proving

- The statement comes first. If we write it, review it for fidelity to the source before anything else, since a wrong statement wastes the proof.
- Prepare the submission package (pull request text, hashes, checker evidence) while the proof is being finished, so only the final actions remain.
- If the problem is solved by someone else mid-work, stop unless our proof is at least 5% and 20 counted characters shorter than theirs. In that case, submit it as a modification of their file.
- If a proof stalls, write down why, drop it, and pick the next problem.

## Open pull requests

Check every open pull request of ours at the start of each session and whenever a problem is finished. Act when:

- **CI fails or a reviewer comments**: fix and push.
- **A rival proof merges first**: rebase ours as a shorter replacement if it qualifies, otherwise close it.
- **A pull request sits untouched past the merger's two-hour rescan window**: it may need a new commit to be picked up.
- **A statement merges**: recheck the proof against the exact merged bytes and submit at once.
- **A watcher stops**: read its reason. It must recheck on its own after a platform tool update, and stop only on a real failure.
- **A pull request of ours is old and can no longer merge**: close it; no approval is needed. It qualifies when the merger declined it or the file on `main` is someone else's, and ours is not a qualifying shorter replacement. Example: #7242 (A267622 proof), declined after #7360 merged first and still open two days later. Authors can close their own pull requests on the platform repository.

## Housekeeping

- Commit and push finished work to `main`. Do not commit unlicensed copies of third-party sources; keep links and hashes.
- Keep [PLAN.md](PLAN.md) current after every status change.
- Add a short entry to [LESSONS.md](LESSONS.md) when something cost us time or a merge.
