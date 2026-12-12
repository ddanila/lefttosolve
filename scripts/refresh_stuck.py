#!/usr/bin/env python3
"""Start the check on our open pull requests that never got one, by pushing one empty commit to each.

  python3 scripts/refresh_stuck.py            # every pull request listed in SINGLES.md
  python3 scripts/refresh_stuck.py 207261 ... # only these numbers (their file must be in this checkout)

Why: under load GitHub drops the event that starts the platform's check. A pull request without a workflow run is
not in line at all. On 2026-12-06, 14 of 22 single pull requests had no run five hours after opening while the
other 8 were checked within minutes and merged within the hour; two of the 14 lost the solve in that time. One empty
commit started the check on every one of them.

For each open pull request: a run on its head normally prevents a refresh. A startup failure with no jobs counts
as a missing check once the exact run's job inventory confirms it. If upstream main already has its file, the tool
says so (run on_main.py). Otherwise it adds one empty commit through the API. It adds a
second only after six hours without a run near the frontier. Never push a third.

Inspect at 15 minutes. A first refresh requires a full hour without a run.
A deferred result needs a scheduled exact PR recheck.
"""
import datetime as dt
import re
import sys

import on_main
import status
import send_singles as singles

UP = singles.UPSTREAM
MESSAGE = 'Trigger the check'
REFRESH_MESSAGES = {
    MESSAGE,
    'Refresh for the merger rescan (no content change)',
    'Re-trigger the check now that the statement is on main (no content change)',
}


def decide(state, runs, on_main_blob, ours_blob, refreshes, last_age_minutes, number=0, health=None):
    """What to do with one pull request: a word for the report, and whether to push."""
    if state != 'open':
        return state, False
    if runs:
        return 'has a check', False
    if on_main_blob:
        return ('our file is on main' if on_main_blob == ours_blob else 'SOMEONE ELSE IS ON MAIN: run on_main.py'), False
    if refreshes >= 2:
        return 'two refreshes already and still no check: tell Danila', False
    if not status.refresh_allowed({'number': number, 'refreshes': refreshes,
                                   'head_age_minutes': last_age_minutes}, health or {}):
        return 'wait for minimum age and verified frontier', False
    return 'REFRESHED', True


def started_runs(answer, head):
    """Retry a startup failure only when every run on the head had zero jobs."""
    count = answer['total_count']
    runs = answer.get('workflow_runs', [])
    if not count or count != len(runs) or not all(
        run.get('head_sha') == head and run.get('status') == 'completed'
        and run.get('conclusion') == 'startup_failure' for run in runs
    ):
        return count, ''
    for run in runs:
        jobs, problem = singles.api(
            f"repos/{UP}/actions/runs/{run['id']}/jobs?per_page=1", attempts=1
        )
        if jobs is None or type(jobs.get('total_count')) is not int:
            return None, problem or 'invalid startup-failure job inventory'
        if jobs['total_count']:
            return count, ''
    return 0, ''


def refresh(fork, branch, head, tree):
    """Update the branch once and check where it landed, even after an ambiguous reply."""
    endpoint = f'repos/{fork}/git'
    ref_path = f'{endpoint}/ref/heads/{branch}'
    ref, problem = singles.api(ref_path, attempts=1)
    if not ref or ref['object']['sha'] != head:
        return f'deferred (fork head differs or is unreadable: {problem or "waiting for PR head"})', False

    # A check may appear while we inspect the workflow and branch history.
    checks, problem = singles.api(f'repos/{UP}/commits/{head}/check-runs?per_page=1', attempts=1)
    if (problem or not isinstance(checks, dict) or type(checks.get('total_count')) is not int
            or checks['total_count'] < 0 or not isinstance(checks.get('check_runs'), list)):
        return f'deferred (commit checks unreadable: {problem or "invalid inventory"})', False
    if checks['total_count'] or checks['check_runs']:
        return 'deferred (check visible on the current head)', False

    new, problem = singles.api(f'{endpoint}/commits',
                               dict(message=MESSAGE, tree=tree, parents=[head]), 'POST')
    if not new:
        return f'deferred (commit creation: {problem})', False

    candidate = new['sha']
    print(f'  Attempting refresh of {fork}:{branch} from {head} to {candidate}', flush=True)
    _, write_problem = singles.api(f'{endpoint}/refs/heads/{branch}',
                                  dict(sha=candidate, force=False), 'PATCH')
    ref, read_problem = singles.api(ref_path, attempts=1)
    observed = ref['object']['sha'] if ref else None
    if observed == candidate:
        return 'REFRESHED', True
    diagnostic = ' | '.join(p for p in (write_problem, read_problem) if p)
    return (f'deferred (branch update to {candidate} unverified; '
            f'last observed head {observed or "unavailable"}; {diagnostic or "ref differs"})'), False


def main():
    rows = re.findall(r'- `((?:proofs|reductions)/[^`]+)` #(\d+)', singles.RECORD.read_text(encoding='utf-8'))
    if sys.argv[1:]:
        rows = [row for row in rows if row[1] in sys.argv[1:]]
    if not rows:
        sys.exit("refresh_stuck: no matching pull requests in SINGLES.md")
    user, problem = singles.api('user')
    if not user:
        sys.exit(f'refresh_stuck: GitHub did not answer ({problem}); schedule an exact recheck')
    fork = f'{user["login"]}/{UP.split("/")[1]}'
    health = {}
    points = status.frontier_history()
    now = dt.datetime.now(dt.timezone.utc)
    if points and dt.timedelta(0) <= now - points[-1][0] <= dt.timedelta(hours=3):
        at, number = points[-1]
        rate, _ = status.frontier_rate(number, at, points)
        health = {'frontier': number, 'merge_rate': rate}
    pushed = 0
    for path, number in rows:
        if cooldown := singles.queue_cooldown(include_scan_failure=False):
            print(f'#{number} {path}: deferred ({cooldown})')
            continue
        pr, problem = singles.api(f'repos/{UP}/pulls/{number}', attempts=1)
        if not pr:
            print(f'#{number} {path}: unreadable ({problem}); schedule an exact recheck')
            continue
        state = 'open' if pr['state'] == 'open' else ('merged' if pr.get('merged') else 'closed')
        head, branch = pr['head']['sha'], pr['head']['ref']
        runs = main_blob = None
        refreshes, age = 0, 10**6
        if state == 'open':
            if (pr['head'].get('repo') or {}).get('full_name', '').lower() != fork.lower():
                print(f'#{number} {path}: head is outside the authenticated fork')
                continue
            answer, problem = singles.api(f'repos/{UP}/actions/runs?head_sha={head}', attempts=1)
            if answer is None:
                print(f'#{number} {path}: checks unreadable ({problem}); schedule an exact recheck')
                continue
            runs, problem = started_runs(answer, head)
            if runs is None:
                print(f'#{number} {path}: startup failure unreadable ({problem}); schedule an exact recheck')
                continue
            if not runs:
                there, problem = singles.api(f'repos/{UP}/contents/{path}?ref=main', attempts=1)
                if not there and 'HTTP 404' not in problem:
                    print(f'#{number} {path}: main unreadable ({problem}); schedule an exact recheck')
                    continue
                main_blob = there['sha'] if there else None
                commit, problem = singles.api(f'repos/{fork}/git/commits/{head}', attempts=1)
                if not commit:
                    print(f'#{number} {path}: head unreadable ({problem}); schedule an exact recheck')
                    continue
                cursor = commit
                while cursor['message'] in REFRESH_MESSAGES and len(cursor['parents']) == 1:
                    refreshes += 1
                    if refreshes == 2:
                        break
                    parent = cursor['parents'][0]['sha']
                    cursor, problem = singles.api(f'repos/{fork}/git/commits/{parent}', attempts=1)
                    if not cursor:
                        break
                if not cursor:
                    print(f'#{number} {path}: history unreadable ({problem}); schedule an exact recheck')
                    continue
                made = status.parse_time(commit['committer']['date'])
                age = (dt.datetime.now(dt.timezone.utc) - max(made, status.parse_time(pr['created_at']))).total_seconds()/60
        word, push = decide(state, runs, main_blob, on_main.blob_id((singles.ROOT/path).read_bytes()), refreshes, age, int(number), health)
        if push:
            word, moved = refresh(fork, branch, head, commit['tree']['sha'])
            pushed += moved
        print(f'#{number} {path}: {word}', flush=True)
    print(f'refresh_stuck: looked at {len(rows)} pull requests, refreshed {pushed}')


if __name__ == '__main__':
    main()
