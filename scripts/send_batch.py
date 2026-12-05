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

Exit status: 0 sent, or nothing to send; 1 a read or write failed, nothing half-done is left as a pull request.
"""
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import on_main

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = on_main.UPSTREAM
RECORD = ROOT/'BATCHED.md'       # tracked, so the other machine sees what was sent
MAX_FILES = 200


def api(path, body=None, method=None, attempts=5, pause=12, timeout=120):
    """(parsed answer, error text). Reads and content-addressed writes are safe to repeat."""
    args = ['gh', 'api', path]
    if method:
        args += ['--method', method]
    problem = ''
    for attempt in range(attempts):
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
            if result.returncode == 0:
                try:
                    return json.loads(result.stdout), ''
                except ValueError:
                    problem = 'unreadable answer'
            else:
                problem = (result.stderr or result.stdout).strip()[:200]
                if 'HTTP 422' in problem or 'HTTP 404' in problem or 'HTTP 403' in problem:
                    return None, problem          # not a load problem: repeating will not help
        if attempt+1 < attempts:
            time.sleep(pause)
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


def choose(plan_rows, tree, statements, sent, read=lambda path: (ROOT/path).read_bytes()):
    """(files to send {path: bytes}, [(path, reason left out)])."""
    take, left = {}, []
    for path, receipt, head, rivals in plan_rows:
        try:
            data = read(path)
        except OSError:
            left.append((path, 'the file is not in this checkout'))
            continue
        need = prerequisite(path)
        if path in sent:
            reason = 'already in an earlier batch'
        elif not re.match(r'none\b', rivals, re.I):
            reason = 'an earlier rival filing is recorded'
        elif not checked(data, head):
            reason = 'the local bytes are not the checked ones recorded in PLAN.md'
        elif path in tree:
            reason = 'main already has a file at this path (run on_main.py)'
        elif need not in (statements if need.startswith('statements/') else tree):
            reason = f'{need} is not on main yet'
        else:
            take[path] = data
            continue
        left.append((path, reason))
    return take, left


def statements_on_main(revision, needed):
    """The needed statement paths that exist on main at this commit, or None when it could not be read."""
    data, _ = api(f'repos/{UPSTREAM}/git/trees/{revision}:statements', attempts=3, pause=10)
    if isinstance(data, dict) and not data.get('truncated'):
        names = {f'statements/{item["path"]}' for item in data['tree']}
        return {path for path in needed if path in names}
    found = set()                       # the listing is large and sometimes times out: ask for each file instead
    for path in sorted(needed):
        answer, problem = api(f'repos/{UPSTREAM}/contents/{path}?ref={revision}', attempts=3, pause=6, timeout=40)
        if answer:
            found.add(path)
        elif 'HTTP 404' not in problem:
            return None
        time.sleep(0.5)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--send', action='store_true', help='open the pull request (default: only show the plan)')
    parser.add_argument('--agent', default='codex')
    parser.add_argument('--model', default='gpt-6')
    options = parser.parse_args()

    user, problem = api('user')
    head, problem2 = api(f'repos/{UPSTREAM}/git/ref/heads/main')
    if not user or not head:
        sys.exit(f'send_batch: GitHub did not answer ({problem or problem2}). Nothing sent; run it again')
    handle, revision = user['login'], head['object']['sha']
    plan_rows = rows((ROOT/'PLAN.md').read_text(encoding='utf-8'))
    tree = {}
    for folder in on_main.FOLDERS:
        data, problem = api(f'repos/{UPSTREAM}/git/trees/{revision}:{folder}', attempts=4)
        if not isinstance(data, dict) or data.get('truncated'):
            sys.exit(f'send_batch: could not read {folder}/ on main ({problem}). Nothing sent; run it again')
        tree.update({f'{folder}/{item["path"]}': item['sha'] for item in data['tree']})
    wanted = {need for path, *_ in plan_rows if (need := prerequisite(path)).startswith('statements/')}
    statements = statements_on_main(revision, wanted)
    if statements is None:
        sys.exit('send_batch: could not read the statements on main. Nothing sent; run it again')
    take, left = choose(plan_rows, tree, statements, already_batched())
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
        existing, _ = api(f'repos/{fork}/git/ref/heads/{branch}', attempts=1)
        if existing and existing['object']['sha'] == new['sha']:
            break
        _, problem = api(f'repos/{fork}/git/refs', dict(ref=f'refs/heads/{branch}', sha=new['sha']), 'POST', attempts=1)
        time.sleep(30)
    else:
        sys.exit(f'send_batch: the branch was not created ({problem}). Nothing sent; run it again')
    compared, problem = api(f'repos/{UPSTREAM}/compare/{revision}...{handle}:{branch}', attempts=6, pause=15)
    names = {item['filename'] for item in compared.get('files', [])} if compared else None
    if names != set(take) or compared.get('ahead_by') != 1 or compared.get('behind_by') != 0:
        sys.exit(f'send_batch: the branch {branch} does not change exactly the chosen files ({problem or "diff differs"}). '
                 'No pull request was opened; delete the branch and run it again')
    number = None
    for attempt in range(12):          # creation can answer 502 after the pull request was made: look before retrying
        found, _ = api(f'repos/{UPSTREAM}/pulls?head={handle}:{branch}&state=all', attempts=2)
        if found:
            number = found[0]['number']
            break
        opened, problem = api(f'repos/{UPSTREAM}/pulls', dict(title=title, head=f'{handle}:{branch}', base='main', body=body),
                              'POST', attempts=1)
        if opened:
            number = opened['number']
            break
        print(f'  pull request not created yet ({problem[:120]}); waiting a minute')
        time.sleep(60)
    stamp = dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d %H:%M UTC')
    where = f'#{number}' if number else f'NO PULL REQUEST YET, branch {branch}'
    with RECORD.open('a', encoding='utf-8') as record:
        if record.tell() == 0:
            record.write('# Batch pull requests we sent\n\nWritten by `scripts/send_batch.py`. A path listed here is '
                         'never put into a second batch.\n')
        record.write(f'\n## {where}, {stamp}, branch `{branch}`, commit `{new["sha"][:12]}` on upstream `{revision[:12]}`\n\n'
                     + ''.join(f'- `{path}`\n' for path in take))
    if not number:
        sys.exit(f'send_batch: the branch {branch} is on the fork but the pull request was not created. Open it by hand '
                 f'with the title "{title}"; the files are recorded in BATCHED.md')
    print(f'send_batch: opened https://github.com/{UPSTREAM}/pull/{number} with {len(take)} files. Commit BATCHED.md '
          'and note the number in PLAN.md')


if __name__ == '__main__':
    main()
