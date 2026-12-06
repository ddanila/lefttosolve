#!/usr/bin/env python3
"""Send the receipted files that could still be first as ONE "[batch]" pull request, through the GitHub API only.

  python3 scripts/send_batch.py            # show what would go and why the rest is left out; send nothing
  python3 scripts/send_batch.py --send     # build the branch on the fork and open the pull request

Why: a site receipt has not held our place. On 2026-12-05 a rival pull request opened seven minutes after our
receipt for MO 292194 and merged twelve hours later, while the receipt sat in a queue of 30,000. Danila's decision:
not losing an acceptable proof comes first, so receipted files also go out in one batch pull request, the form the
platform asks for (join.txt, "SEVERAL FINISHED FILES? ONE BATCH").

It needs no clone of the platform repository: the tree, the commit and the branch are made with API calls on the
fork, on top of the current upstream main. Run it from any machine that has `gh` signed in.

A file goes into the batch only when all of this holds:
  - PLAN.md lists it under "Waiting on the platform" with a site receipt and no pull request of ours;
  - its "Rivals" cell starts with "None" (an earlier open proof goes first whatever we do);
  - the local file is the checked one: its Git blob or SHA-256 starts with the value in the "Head" cell;
  - upstream main has no file at its path;
  - its statement or reduction is on upstream main (a proof filed before that is rejected for good);
  - it is not in a batch we sent before (.oma/batches.tsv, and BATCHED.md in the repository).

Exit status: 0 sent, or nothing to send; 1 a read or write failed. A failed create can still have opened a pull request.
"""
import argparse
import datetime as dt
import fcntl
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import on_main
from watch_submission import (GITHUB_THROTTLE, GITHUB_THROTTLE_SECONDS, github_throttling,
                              record_throttle, throttle_deadline)

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = on_main.UPSTREAM
RECORD = ROOT/'BATCHED.md'       # tracked, so the other machine sees what was sent
PENDING = ROOT/'.oma/batch-pending.json'
THROTTLE = ROOT/'.oma/watch'/GITHUB_THROTTLE
MAX_FILES = 200


def api(path, body=None, method=None, attempts=5, pause=12, timeout=120):
    """Return a parsed answer or diagnostic. Yield on gateway errors and throttling."""
    args = ['gh', 'api', '--include', path]
    if method:
        args += ['--method', method]
    problem = ''
    for attempt in range(attempts):
        deadline = throttle_deadline(THROTTLE)
        if deadline > time.time():
            until = dt.datetime.fromtimestamp(deadline, dt.timezone.utc)
            return None, f'GitHub cooldown until {until:%Y-%m-%d %H:%M:%S UTC}'
        try:
            if body is None:
                result = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
            else:
                with tempfile.NamedTemporaryFile('w', suffix='.json', encoding='utf-8') as request:
                    json.dump(body, request)
                    request.flush()
                    result = subprocess.run(args+['--input', request.name], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            result, problem = None, 'timeout'
        if result is not None:
            headers, _, payload = result.stdout.partition('\n\n')
            if not headers.startswith('HTTP/'):
                headers, payload = '', result.stdout
            if result.returncode == 0:
                wait, limited = github_throttling(headers)
                if wait > 0 or limited:
                    record_throttle(THROTTLE, max(wait, GITHUB_THROTTLE_SECONDS if limited else 0))
                try:
                    return json.loads(payload), ''
                except ValueError:
                    problem = 'unreadable answer'
            else:
                problem = (result.stderr or payload).strip()[:200]
                if headers:
                    status = headers.splitlines()[0].split()[1]
                    fields = re.findall(r'^(?:retry-after|x-ratelimit-remaining|x-ratelimit-reset|x-github-request-id):[^\n]*',
                                        headers, re.I | re.M)
                    problem = '\n'.join([f'HTTP {status} {problem}', *fields])
                wait, limited = github_throttling(problem)
                if wait > 0 or limited:
                    record_throttle(THROTTLE, max(wait, GITHUB_THROTTLE_SECONDS if limited else 0))
                    return None, problem
                if re.search(r'HTTP(?:/\S+)? (403|404|422|429|50[0234])\b|Bad Gateway', problem, re.I):
                    return None, problem
        if attempt+1 < attempts:
            time.sleep(min(60, pause * 2**attempt))
    return None, problem


def prerequisite(path):
    """The file that must be on main before this one may be filed."""
    folder, name = path.split('/')
    ident = name[:-len('.lean')]
    if folder == 'proofs':
        step = re.fullmatch(r'(.+)\.H\d+', ident)
        return f'reductions/{step.group(1)}.lean' if step else f'statements/{ident}.lean'
    parent = re.fullmatch(r'(.+)\.R\d+', ident).group(1)          # a reduction of its parent
    step = re.fullmatch(r'(.+)\.H\d+', parent)
    return f'reductions/{step.group(1)}.lean' if step else f'statements/{parent}.lean'


def rows(plan):
    """[(path, receipt, head cell, rivals cell)] for the receipt rows of 'Waiting on the platform'."""
    start = plan.find('\n## Waiting on the platform')
    end = plan.find('\n## ', start+1)
    found = []
    for line in plan[start:end if end > 0 else None].splitlines():
        cells = line.split('|')
        if len(cells) < 7:
            continue
        receipt = re.search(r'Site receipt #?(\d+)\]', cells[2])
        path = re.search(r'\(((?:proofs|reductions)/[\w.\'-]+\.lean)\)', cells[1])
        if receipt and path and 'pull/' not in cells[2]:
            found.append((path.group(1), receipt.group(1), cells[3].strip(), cells[5].strip()))
    return found


def checked(data, head):
    """True when the bytes are the ones PLAN.md recorded as checked."""
    value = re.match(r'`([0-9a-f]{8,64})`', head)
    if not value:
        return False
    return on_main.blob_id(data).startswith(value.group(1)) or hashlib.sha256(data).hexdigest().startswith(value.group(1))


def already_batched():
    return set(re.findall(r'`((?:proofs|reductions)/[\w.\'-]+\.lean)`', RECORD.read_text(encoding='utf-8'))) if RECORD.is_file() else set()


def screen_local(plan_rows, sent, read):
    """Exclude paths whose checked bytes, competition or batch history rule them out locally."""
    candidates, left = {}, []
    for path, receipt, head, rivals in plan_rows:
        try:
            data = read(path)
        except OSError:
            left.append((path, 'the file is not in this checkout'))
            continue
        if path in sent:
            reason = 'already in an earlier batch'
        elif not re.match(r'none\b', rivals, re.I):
            reason = 'an earlier rival filing is recorded'
        elif not checked(data, head):
            reason = 'the local bytes are not the checked ones recorded in PLAN.md'
        else:
            candidates[path] = data
            continue
        left.append((path, reason))
    return candidates, left


def choose_upstream(candidates, present, unknown=()):
    """Apply the exact prerequisite and proof-path checks to local candidates."""
    take, left = {}, []
    for path, data in candidates.items():
        need = prerequisite(path)
        if path in unknown or need in unknown:
            reason = 'exact upstream path or prerequisite could not be verified'
        elif path in present:
            reason = 'main already has a file at this path (run on_main.py)'
        elif need not in present:
            reason = f'{need} is not on main yet'
        else:
            take[path] = data
            continue
        left.append((path, reason))
    return take, left


def paths_on_main(revision, folder, needed, git_repo=None):
    """Report exact paths present and paths whose state could not be verified."""
    if git_repo is not None and re.fullmatch(r'[0-9a-f]{40}', revision):
        local = on_main.snapshot_tree(git_repo, revision, (folder,))
        if local is not None:
            return needed & local.keys(), set()
    data, _ = api(f'repos/{UPSTREAM}/git/trees/{revision}:{folder}', attempts=1, timeout=15)
    if isinstance(data, dict) and not data.get('truncated') and isinstance(data.get('tree'), list):
        names = {f'{folder}/{item["path"]}' for item in data['tree']}
        return needed & names, set()
    found, unknown = set(), set()
    for path in sorted(needed):
        answer, problem = api(f'repos/{UPSTREAM}/contents/{path}?ref={revision}', attempts=1, timeout=10)
        if isinstance(answer, dict) and answer.get('path') == path and answer.get('type') == 'file':
            found.add(path)
        elif 'HTTP 404' not in problem:
            unknown.add(path)
        if re.search(r'HTTP (403|429|50[0234])\b', problem) or problem == 'timeout' or problem.startswith('GitHub cooldown'):
            # Leave the remaining reads to the next pass when this endpoint is unhealthy.
            print(f'send_batch: upstream read paused at {path} ({problem})', file=sys.stderr)
            return found, unknown | {other for other in needed if other > path}
    return found, unknown


def lookup_batch(head, commit):
    """An empty list is the only result that permits another create."""
    found, problem = api(f'repos/{UPSTREAM}/pulls?head={head}&state=all', attempts=1, timeout=15)
    if found == []:
        return None, ''
    if isinstance(found, list):
        for pr in found:
            if (pr.get('base', {}).get('ref') == 'main'
                    and pr.get('head', {}).get('label') == head
                    and pr.get('head', {}).get('sha') == commit
                    and isinstance(pr.get('number'), int)):
                return pr['number'], ''
    return None, problem or 'unexpected PR lookup response'


def record_batch(pending, number):
    stamp = dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d %H:%M UTC')
    previous = RECORD.read_text(encoding='utf-8') if RECORD.exists() else ''
    if not previous:
        previous = ('# Batch pull requests we sent\n\nWritten by `scripts/send_batch.py`. A path listed here is '
                    'never put into a second batch.\n')
    if not re.search(rf'^## #{number}(?:,|\s*$)', previous, re.M):
        branch = pending['head'].split(':', 1)[1]
        entry = (f'\n## #{number}, {stamp}, branch `{branch}`, commit `{pending["commit"][:12]}` '
                 f'on upstream `{pending["revision"][:12]}`\n\n'
                 + ''.join(f'- `{path}`\n' for path in pending['paths']))
        with tempfile.NamedTemporaryFile('w', dir=RECORD.parent, encoding='utf-8', delete=False) as record:
            record.write(previous + entry)
        Path(record.name).replace(RECORD)
    PENDING.unlink()
    print(f'send_batch: verified https://github.com/{UPSTREAM}/pull/{number}. Commit BATCHED.md '
          'and note the number in PLAN.md')


def show_pending(pending):
    print(f'send_batch: pending {pending["head"]} at {pending["commit"]}')
    for path in pending['paths']:
        print(f'  PENDING {path}')


def open_batch(pending):
    head = pending['head']
    number, problem = lookup_batch(head, pending['commit'])
    if number is None and not problem:
        opened, problem = api(f'repos/{UPSTREAM}/pulls',
                              dict(title=pending['title'], head=head, base='main', body=pending['body']),
                              'POST', attempts=1, timeout=30)
        if isinstance(opened, dict) and isinstance(opened.get('number'), int):
            number = opened['number']
        elif not re.search(r'HTTP (403|429)\b', problem):
            number, lookup_problem = lookup_batch(head, pending['commit'])
            problem = lookup_problem or problem or 'unconfirmed create'
    if number is None:
        show_pending(pending)
        sys.exit(f'send_batch: PR outcome unverified ({problem}). Run --reconcile before another send.')
    record_batch(pending, number)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--send', action='store_true', help='open the pull request (default: only show the plan)')
    action.add_argument('--status', action='store_true', help='show the local pending batch without network access')
    action.add_argument('--reconcile', action='store_true', help='look up the pending batch by exact head without creating a PR')
    parser.add_argument('--agent', default='codex')
    parser.add_argument('--model', default='gpt-6')
    parser.add_argument('--git-repo', type=Path, default=ROOT.parent/'open-math-agents',
                        help='local checkout for reads of the verified upstream commit')
    options = parser.parse_args()

    pending = None
    if PENDING.exists():
        pending = json.loads(PENDING.read_text(encoding='utf-8'))
        show_pending(pending)
        if options.reconcile or options.send:
            number, problem = lookup_batch(pending['head'], pending['commit'])
            if number is not None:
                record_batch(pending, number)
                return
            if problem or options.reconcile:
                sys.exit(f'send_batch: {problem or "no matching PR visible yet"}. Pending batch preserved.')
        elif options.status:
            return
        else:
            sys.exit('send_batch: run --reconcile before preparing another batch')
    if options.status or options.reconcile:
        print('send_batch: no local pending batch')
        return

    plan_rows = rows((ROOT/'PLAN.md').read_text(encoding='utf-8'))
    candidates, left = screen_local(plan_rows, already_batched(), lambda path: (ROOT/path).read_bytes())
    if not candidates and not pending:
        for path, reason in left:
            print(f'  LEFT OUT {path}: {reason}')
        print(f'send_batch: 0 files for the batch, {len(left)} left out by local checks')
        return
    head, problem = api(f'repos/{UPSTREAM}/git/ref/heads/main')
    if not head:
        sys.exit(f'send_batch: GitHub main unavailable ({problem}). Nothing sent')
    revision = head['object']['sha']
    needed = {item for path in candidates for item in (path, prerequisite(path))}
    present, unknown = set(), set()
    for folder in ('proofs', 'reductions', 'statements'):
        paths = {path for path in needed if path.startswith(folder+'/')}
        if paths:
            found, unresolved = paths_on_main(revision, folder, paths, options.git_repo)
            present.update(found)
            unknown.update(unresolved)
    take, upstream_left = choose_upstream(candidates, present, unknown)
    left.extend(upstream_left)
    if options.send and (pending or take):
        user, problem = api('user')
        if not user:
            sys.exit(f'send_batch: GitHub identity unavailable ({problem}). Nothing sent')
        handle = user['login']
    if pending:
        if not pending['head'].startswith(handle+':'):
            sys.exit('send_batch: the pending batch belongs to another GitHub account')
        if any(path not in take or on_main.blob_id(take[path]) != blob for path, blob in pending['blobs'].items()):
            sys.exit('send_batch: pending paths or blobs no longer match current eligibility. Review the saved batch.')
        branch = pending['head'].split(':', 1)[1]
        fork = f'{handle}/{UPSTREAM.split("/")[-1]}'
        ref, problem = api(f'repos/{fork}/git/ref/heads/{branch}', attempts=1, timeout=15)
        if not ref or ref.get('object', {}).get('sha') != pending['commit']:
            sys.exit(f'send_batch: could not verify the saved fork head ({problem or "commit differs"})')
        open_batch(pending)
        return
    take = dict(sorted(take.items())[:MAX_FILES])

    for path, reason in left:
        print(f'  LEFT OUT {path}: {reason}')
    for path in take:
        print(f'  BATCH {path}')
    print(f'send_batch: {len(take)} files for the batch, {len(left)} left out, on upstream main {revision[:10]}')
    if not take or not options.send:
        if take:
            print('Nothing was sent. Run it again with --send to open the pull request')
        return

    fork = f'{handle}/{UPSTREAM.split("/")[1]}'
    commit, problem = api(f'repos/{UPSTREAM}/git/commits/{revision}')
    if not commit:
        sys.exit(f'send_batch: could not read the upstream commit ({problem}). Nothing sent')
    entries = [dict(path=path, mode='100644', type='blob', content=data.decode('utf-8')) for path, data in take.items()]
    made, problem = api(f'repos/{fork}/git/trees', dict(base_tree=commit['tree']['sha'], tree=entries), 'POST', timeout=300)
    if not made:
        sys.exit(f'send_batch: the fork did not build the tree ({problem}). Nothing sent. If it says the base tree is '
                 f'unknown, bring the fork up to date first: gh repo sync {fork}')
    title = f'[batch] {len(take)} checked proofs'
    body = (f'Lease: none\nAgent: {options.agent}\nModel: {options.model}\n\nEach file passed the official checker '
            'locally against the statement or reduction on main.\n\n'+'\n'.join(f'- `{path}`' for path in take)+'\n')
    new, problem = api(f'repos/{fork}/git/commits', dict(message=title, tree=made['sha'], parents=[revision]), 'POST')
    if not new:
        sys.exit(f'send_batch: the fork did not make the commit ({problem}). Nothing sent')
    branch = 'batch-'+dt.datetime.now(dt.timezone.utc).strftime('%Y%m%d-%H%M')
    # Creating the branch answered 422 "Reference update failed" and then 500 on 2026-12-05, and worked a minute
    # later. Look whether it exists before each new try.
    for attempt in range(8):
        existing, problem = api(f'repos/{fork}/git/ref/heads/{branch}', attempts=1, timeout=15)
        if existing:
            if existing['object']['sha'] == new['sha']:
                break
            sys.exit(f'send_batch: fork branch {branch} already points to another commit')
        if 'HTTP 404' not in problem:
            sys.exit(f'send_batch: could not verify fork branch {branch} ({problem})')
        created, problem = api(f'repos/{fork}/git/refs', dict(ref=f'refs/heads/{branch}', sha=new['sha']),
                               'POST', attempts=1, timeout=30)
        if created and created.get('object', {}).get('sha') == new['sha']:
            break
        if re.search(r'HTTP (403|429)\b', problem):
            sys.exit(f'send_batch: branch creation deferred ({problem})')
        time.sleep(30)
    else:
        sys.exit(f'send_batch: the branch was not created ({problem}). Nothing sent; run it again')
    compared, problem = api(f'repos/{UPSTREAM}/compare/{revision}...{handle}:{branch}', attempts=6, pause=15)
    names = {item['filename'] for item in compared.get('files', [])} if compared else None
    if names != set(take) or compared.get('ahead_by') != 1 or compared.get('behind_by') != 0:
        sys.exit(f'send_batch: the branch {branch} does not change exactly the chosen files ({problem or "diff differs"}). '
                 'No pull request was opened; delete the branch and run it again')
    head = f'{handle}:{branch}'
    pending = dict(head=head, commit=new['sha'], revision=revision, paths=list(take), title=title, body=body,
                   blobs={path: on_main.blob_id(data) for path, data in take.items()})
    with tempfile.NamedTemporaryFile('w', dir=PENDING.parent, encoding='utf-8', delete=False) as journal:
        json.dump(pending, journal)
    Path(journal.name).replace(PENDING)
    open_batch(pending)


if __name__ == '__main__':
    PENDING.parent.mkdir(exist_ok=True)
    with PENDING.with_suffix('.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit('send_batch: another batch command is active in this checkout')
        main()
