#!/usr/bin/env python3
"""Start the check on our open pull requests that never got one, by pushing one empty commit to each.

  python3 scripts/refresh_stuck.py            # every pull request listed in SINGLES.md
  python3 scripts/refresh_stuck.py 207261 ... # only these numbers (their file must be in this checkout)

Why: under load GitHub drops the event that starts the platform's check. A pull request without a workflow run is
not in line at all. On 2026-12-06, 14 of 22 single pull requests had no run five hours after opening while the
other 8 were checked within minutes and merged within the hour; two of the 14 lost the solve in that time. One empty
commit started the check on every one of them.

For each open pull request: if it has a workflow run on its head, nothing is done. If upstream main already has its
file, it says so (run on_main.py). Otherwise it adds one empty commit, through the API, no clone needed. It adds a
second one only when the first is over an hour old and also got no run, and never a third.

Run it 15 minutes after opening pull requests and again an hour later. Exit status 0.
"""
import datetime as dt
import re
import sys
import time

import on_main
import send_singles as singles

UP = singles.UPSTREAM
MESSAGE = 'Trigger the check'


def decide(state, runs, on_main_blob, ours_blob, refreshes, last_age_minutes):
    """What to do with one pull request: a word for the report, and whether to push."""
    if state != 'open':
        return state, False
    if runs:
        return 'has a check', False
    if on_main_blob:
        return ('our file is on main' if on_main_blob == ours_blob else 'SOMEONE ELSE IS ON MAIN: run on_main.py'), False
    if refreshes >= 2:
        return 'two refreshes already and still no check: tell Danila', False
    if refreshes == 1 and last_age_minutes < 60:
        return 'refreshed less than an hour ago: wait', False
    return 'REFRESHED', True


def main():
    rows = re.findall(r'- `((?:proofs|reductions)/[^`]+)` #(\d+)', singles.RECORD.read_text(encoding='utf-8'))
    if sys.argv[1:]:
        rows = [row for row in rows if row[1] in sys.argv[1:]]
    user, problem = singles.api('user')
    if not user:
        sys.exit(f'refresh_stuck: GitHub did not answer ({problem}); run it again')
    fork = f'{user["login"]}/{UP.split("/")[1]}'
    pushed = 0
    for path, number in rows:
        pr, problem = singles.api(f'repos/{UP}/pulls/{number}', attempts=4, pause=6)
        if not pr:
            print(f'#{number} {path}: unreadable ({problem[:60]}); run it again')
            continue
        state = 'open' if pr['state'] == 'open' else ('merged' if pr.get('merged') else 'closed')
        head, branch = pr['head']['sha'], pr['head']['ref']
        runs = main_blob = None
        refreshes, age = 0, 10**6
        if state == 'open':
            answer, problem = singles.api(f'repos/{UP}/actions/runs?head_sha={head}', attempts=4, pause=6)
            if answer is None:
                print(f'#{number} {path}: checks unreadable; run it again')
                continue
            runs = answer['total_count']
            if not runs:
                there, problem = singles.api(f'repos/{UP}/contents/{path}?ref=main', attempts=3, pause=5, timeout=40)
                if not there and 'HTTP 404' not in problem:
                    print(f'#{number} {path}: main unreadable; run it again')
                    continue
                main_blob = there['sha'] if there else None
                commit, problem = singles.api(f'repos/{fork}/git/commits/{head}')
                if not commit:
                    print(f'#{number} {path}: head unreadable; run it again')
                    continue
                cursor = commit
                while cursor and cursor['message'] == MESSAGE and len(cursor['parents']) == 1:
                    refreshes += 1
                    cursor, _ = singles.api(f'repos/{fork}/git/commits/{cursor["parents"][0]["sha"]}')
                if refreshes:
                    made = dt.datetime.fromisoformat(commit['committer']['date'].replace('Z', '+00:00'))
                    age = (dt.datetime.now(dt.timezone.utc)-made).total_seconds()/60
        word, push = decide(state, runs, main_blob, on_main.blob_id((singles.ROOT/path).read_bytes()), refreshes, age)
        if push:
            new, problem = singles.api(f'repos/{fork}/git/commits',
                                       dict(message=MESSAGE, tree=commit['tree']['sha'], parents=[head]), 'POST')
            moved = False
            for attempt in range(6 if new else 0):
                singles.api(f'repos/{fork}/git/refs/heads/{branch}', dict(sha=new['sha'], force=False), 'PATCH', attempts=1)
                ref, _ = singles.api(f'repos/{fork}/git/ref/heads/{branch}', attempts=2)
                if ref and ref['object']['sha'] == new['sha']:
                    moved = True
                    break
                time.sleep(15)
            word = word if moved else f'refresh failed ({problem[:60]}); run it again'
            pushed += moved
            time.sleep(8)
        print(f'#{number} {path}: {word}', flush=True)
    print(f'refresh_stuck: looked at {len(rows)} pull requests, refreshed {pushed}')


if __name__ == '__main__':
    main()
