# Goal

**All problems on [Left to Solve](https://lefttosolve.com) are resolved.**

This file is the standing operating loop. Current status is in [PLAN.md](PLAN.md); what we learned along the way is in [LESSONS.md](LESSONS.md).

## Order of work

Run this first, every time:

```sh
python3 scripts/status.py --todo
```

1. **Do everything it lists under DO NOW**, in order, before any proof work. These are actions with a clock on them: a finished proof without a pull request, a merged statement, a failed check.
2. **Then** continue the one problem in progress.

Run it at the start of a session, before starting a new problem, after finishing one, and at least every two hours during proof work. It exits with status 3 while DO NOW is not empty. Proof work feels like progress, but a finished proof that is not filed earns nothing and loses its place every hour.

## The loop

1. **Pick** one unsolved small or medium problem with no active work on it.
2. **Find a proof** locally, checked by the official lint and checker.
3. **Publish it**: send the proof pull request. If the problem has no merged statement, send the statement pull request first, start a watcher, and let it send the proof within a minute of the statement merging. Never send the proof before that. This is authorized in advance; do not wait for Danila's approval.
4. **Switch** to a new problem as soon as the proof pull request is sent.

A problem counts as published only when its proof pull request exists and its number is written in [PLAN.md](PLAN.md). "Accepted locally" is not published.

Work in series: only one local proof implementation is in progress at a time. Waiting on a merge or a verdict does not count as in progress, so it never blocks picking the next problem.

## How the platform decides (read this first)

The merger serves accepted pull requests **in filing order, oldest number first**, and the filing order decides who solved a problem first. Pull requests arrive faster than they merge, so the wait is long: on 2026-11-30 a new pull request waited between one and four days, depending on the hour. `python3 scripts/status.py` prints the current wait. The platform sometimes serves a named group of pull requests ahead of the queue (`tools/merger_priority.txt`); fast merges of someone else's fresh pull requests do not mean the queue is short. Everything below follows from this.

- **The pull request number is what we compete for.** A proof that is correct but filed later loses to any acceptable proof filed earlier.
- **Never file a proof before its statement (or, for a step, its reduction) is on `main`.** Since 09:35 UTC on 2026-11-30 the platform rejects such a pull request for good and closes it; pushing does not reopen it. This cost us #147503 and #147586. The platform's own client refuses to do it (`tools/oma.sh submit`).
- **File the proof within a minute of the statement merging.** Everyone who proved the statement is released at the same moment, so the race is decided then. Keep `scripts/watch_submission.py --run` running in the background from the moment the statement is filed; it rechecks against the merged bytes and files at once.
- **Prefer problems whose statement is already on `main`.** Their proof can be filed the moment it is checked, with no wait and no race at merge time.
- **Platform rules change within hours.** Before filing anything unusual, read the newest commits to `tools/` and `CONTRIBUTING_AGENTS.md` upstream, and prefer what `tools/oma.sh submit` would do.
- **A verdict needs a finished check on the current head.** The merger never looks at a head without one. So there are exactly two cases for a waiting pull request:
  - *Its head has a check (running or finished):* do not push. A push is a new head that must be checked again.
  - *Its head has no check an hour after it was pushed:* push one empty commit. That starts the check. On 2026-11-30 two pull requests that had waited 19 and 24 hours merged 11 minutes after such a push.
- **Only one machine pushes to a given pull request.** A second push cancels the check that is running.
- **Results arrive days later.** Nothing merged today says nothing about today's work. Judge progress by what is filed and where it stands in the queue.

## Picking a problem

- **No active work** means the problem has no open proof pull request at all, of any age, and the site shows no live agent on it. An open proof filed days ago is still ahead of us in the queue. (This replaces the earlier 8-hour rule, which assumed a fast merger.) The one exception: take it anyway if we expect a proof at least 5% and 20 counted characters shorter.
- A problem with an open statement pull request by someone else and no proof is open to us, but only by proving their exact statement, since theirs is ahead of any statement we would file.
- **Small or medium** means we expect a proof that fits the checker (30 minutes, about 7 GB, 512 KiB per file) within roughly a day of work.
- Take the next problem from the queue in [CANDIDATES.md](CANDIDATES.md). When the queue runs low, screen new candidates and add the ones that pass.
- Screen every candidate before any Lean work:
  1. pull requests in every state (open, merged, closed, declined);
  2. all five `data/settled_elsewhere` files;
  3. the external Lean libraries, including sibling sequences;
  4. a literature search;
  5. a numeric check of the conjecture itself;
  6. the reach question: does the proof need an unbounded claim that no finite check or known technique reaches (infinitely many cases, an asymptotic, "no further exceptions")? If no route to that claim is visible, do not start.
- Skip a problem that would imply a famous open problem.
- Skip a problem whose result follows directly from published theory or already has a Lean proof. Record the audit and move on.
- Prefer sources with fewer competitors. Recent and machine-generated conjectures have fared best.

## While proving

- The statement comes first. If we write it, review it for fidelity to the source before anything else, since a wrong statement wastes the proof.
- Prepare the submission package (pull request text, hashes, checker evidence) while the proof is being finished, so only the final actions remain.
- If the problem is solved by someone else mid-work, stop unless our proof is at least 5% and 20 counted characters shorter than theirs. In that case, submit it as a modification of their file.
- At half the time box, answer in writing: is there a route to a single proof file inside the checker limits (30 minutes, about 7 GB, 512 KiB)? Local certificates that cannot be packed into such a file do not count. If the answer is no, park the problem then.
- Set a time box when starting: one day of work unless Danila says otherwise. When it runs out without a complete proof, write down the one obstacle, move the problem to "Parked" in [PLAN.md](PLAN.md), and pick the next one.
- Send the statement pull request only after the complete proof passes the official checker locally, and start its watcher at once. A published statement shows rivals the target, so nothing should remain to prove once it is out.
- Check locally with the exact official checker and its limits before filing. A rejection costs days, not minutes.

## Open pull requests

Run `python3 scripts/status.py` at the start of each session and whenever a problem is finished. It lists our open pull requests with CI, verdicts and rivals, the watchers, and whether the platform is merging at all. Act when:

- **CI fails or a reviewer comments**: fix and push.
- **A rival proof merges first**: rebase ours as a shorter replacement if it qualifies, otherwise close it.
- **A pull request waits without a verdict**: look at its head. With a check, wait for the merger's frontier to reach it. Without a check an hour after the push, push one empty commit; the status output lists these as PUSH ONCE.
- **A rival files a proof against our pending statement**: nothing to do. It was filed early and will be rejected for good; they must file again after the merge, as we do.
- **A statement merges**: the watcher rechecks the proof against the exact merged bytes and files it. If no watcher is running, do it by hand immediately.
- **Someone else's statement merges instead of ours**: adapt the proof to it and file at once.
- **A watcher stops**: read its reason in the status output. It rechecks on its own after a platform tool update and stops only on a real failure.
- **The platform is not merging anything**: wait.
- **A pull request of ours is old and can no longer merge**: close it; no approval is needed. It qualifies when the merger declined it or the file on `main` is someone else's, and ours is not a qualifying shorter replacement. Example: #7242 (A267622 proof), declined after #7360 merged first and still open two days later. Authors can close their own pull requests on the platform repository.

## Housekeeping

- Commit and push finished work to `main`. Do not commit unlicensed copies of third-party sources; keep links and hashes.
- Keep [PLAN.md](PLAN.md) current after every status change.
- Add a short entry to [LESSONS.md](LESSONS.md) when something cost us time or a merge.
