#!/usr/bin/env python3
"""Compare every file we have filed with upstream main, in three GitHub requests however many files there are.

  python3 scripts/on_main.py            # what to close, what landed, what to refile as a shorter replacement
  python3 scripts/on_main.py proofs/mo-123456.lean reductions/x.R1.lean   # only these paths: use it before filing
  python3 scripts/on_main.py --batch    # also list the receipted files to send in the next "[batch]" pull request

Once someone else's proof of a problem is on main, a pull request or site receipt of ours that adds the same file
can never merge. The merger asks for such pull requests to be closed at once; each open one slows every merge.
The one way left is the shortest-proof rule: a proof at least 5% and 20 counted characters shorter than the one on
main replaces it when it is filed as a change to that file on a branch based on upstream main. That earns the
shortest-proof record only. The solve stays with whoever merged first.

The full status scan asks GitHub about each pull request and often times out under load. This reads one directory
listing of main per folder instead, so it still works when the scan does not.

Exit status: 0 nothing to do; 3 there are lines to act on; 1 upstream main could not be read.
"""
import base64
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = 'lefttosolve2/open-math-agents'
SITE = 'https://lefttosolve.com'
FOLDERS = ('proofs', 'reductions')


def gh_json(path, attempts=6, pause=8):
    """The parsed answer of a GitHub API read, retried: this repository answers 502 and 429 under load."""
    for attempt in range(attempts):
        result = subprocess.run(['gh', 'api', path], capture_output=True, text=True, timeout=120)
        if result.returncode == 0:
            return json.loads(result.stdout)
        if attempt+1 < attempts:
            time.sleep(pause)
    return None


def main_tree(folders=FOLDERS):
    """{path: blob id} for the given folders of upstream main, or None when one could not be read whole."""
    tree = {}
    for folder in folders:
        data = gh_json(f'repos/{UPSTREAM}/git/trees/main:{folder}')
        if not data or data.get('truncated'):
            return None
        tree.update({f'{folder}/{item["path"]}': item['sha'] for item in data['tree']})
    return tree


def blob_id(data):
    import hashlib
    return hashlib.sha1(b'blob %d\0' % len(data)+data).hexdigest()


def counted(text):
    """About what tools/prooflen.py counts: the characters outside comments and whitespace."""
    out, depth, i = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == '/-':
            depth, i = depth+1, i+2
        elif pair == '-/' and depth:
            depth, i = depth-1, i+2
        elif depth:
            i += 1
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return len(re.sub(r'\s', '', ''.join(out)))


def shorter(ours, theirs):
    """The replacement rule: at least 5% and 20 counted characters shorter."""
    return theirs-ours >= 20 and ours <= theirs*0.95


def our_pull_requests():
    """{path: number} for our open pull requests, from the site (one request, no GitHub)."""
    result = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True, timeout=60)
    handle = result.stdout.strip()
    if not handle:
        return {}
    found = {}
    for view in ('', 'open-rejections'):      # the second view lists pull requests the merger has already declined
        answer = subprocess.run(['curl', '--silent', '--max-time', '30', '--get', f'{SITE}/api/pending',
                                 '--data-urlencode', f'handle={handle}', *(['--data-urlencode', f'view={view}'] if view else [])],
                                capture_output=True, text=True, timeout=40)
        try:
            items = json.loads(answer.stdout).get('submissions', [])
        except ValueError:
            continue
        for item in items if isinstance(items, list) else []:
            if item.get('pr') and item.get('state') != 'accepted':
                for folder in FOLDERS:
                    found.setdefault(f'{folder}/{item["id"]}.lean', item['pr'])
    return found


def waiting_paths(plan):
    """{path: 'receipt N' or ''} for the files named in the 'Waiting on the platform' table of PLAN.md."""
    start = plan.find('\n## Waiting on the platform')
    end = plan.find('\n## ', start+1)
    found = {}
    for line in plan[start:end if end > 0 else None].splitlines():
        receipt = re.search(r'Site receipt #?(\d+)\]\(https://lefttosolve\.com', line.split('|')[2] if line.count('|') > 2 else '')
        for path in re.findall(r'\((?:\.\./)?((?:proofs|reductions)/[\w.\'-]+\.lean)\)', line.split('|')[1] if '|' in line else ''):
            found[path] = f'receipt {receipt.group(1)}' if receipt else ''
    return found


def judge(path, ours, tree, where, fetch):
    """One line for a filed path, or None when main does not have it."""
    if path not in tree:
        return None
    if tree[path] == blob_id(ours):
        return f'LANDED {path}: our exact file is on main. Move its row to "Finished" in PLAN.md'
    label = f' ({where})' if where else ''
    if not path.startswith('proofs/'):
        return (f'CLOSE {path}{label}: main already has a different file at this path and only proofs can be '
                'replaced. Close our pull request for it and move the row to "Skipped"')
    theirs = fetch(tree[path])
    if theirs is None:
        return (f'CHECK {path}{label}: someone else\'s proof is on main and it could not be read. Measure both with '
                'tools/prooflen.py; close ours unless it is 5% and 20 characters shorter')
    a, b = counted(ours.decode('utf-8', 'replace')), counted(theirs.decode('utf-8', 'replace'))
    if shorter(a, b) and '#' not in where and 'receipt' in where:
        return (f'SHORTER, RECEIPT QUEUED {path}{label}: someone else\'s proof is on main; ours counts about {a} '
                f'against {b}. Read the receipt\'s verdict. If the site rejects it as already on main, file ours as a '
                'change to the file on a branch based on upstream main. This earns the record, not the solve')
    if shorter(a, b):
        return (f'REFILE AS SHORTER {path}{label}: someone else\'s proof is on main; ours counts about {a} against '
                f'{b}. Confirm with tools/prooflen.py, then rebase the same pull request branch onto upstream main so that '
                'it changes that file (open a new one only if we have none). Keep it open while its check waits. '
                'This earns the record, not the solve')
    return (f'CLOSE {path}{label}: someone else\'s proof is on main and ours is not 5% and 20 characters shorter '
            f'(about {a} against {b}). Close our pull request for it now and move the row to "Skipped"')


def fetch_blob(sha):
    data = gh_json(f'repos/{UPSTREAM}/git/blobs/{sha}', attempts=3)
    return base64.b64decode(data['content']) if data else None


def main():
    batch = '--batch' in sys.argv[1:]
    asked = [arg for arg in sys.argv[1:] if arg != '--batch']
    if asked:
        filed = {path: '' for path in asked}
    else:
        filed = waiting_paths((ROOT/'PLAN.md').read_text(encoding='utf-8'))
        for path, number in our_pull_requests().items():
            filed[path] = ', '.join(part for part in (f'#{number}', filed.get(path, '')) if part)
    filed = {path: where for path, where in filed.items() if (ROOT/path).is_file()}
    tree = main_tree(sorted({path.split('/')[0] for path in filed} & set(FOLDERS)))
    if tree is None:
        print('ON MAIN: upstream main could not be read. Try again in a few minutes; do not file a new proof unchecked')
        sys.exit(1)
    lines = [line for path, where in sorted(filed.items())
             if (line := judge(path, (ROOT/path).read_bytes(), tree, where, fetch_blob))]
    for line in lines:
        print(line)
    if asked:
        for path in asked:
            if path not in tree and (ROOT/path).is_file():
                print(f'FREE {path}: main has no file at this path')
    if batch:
        # A site receipt has not held our place against a pull request (MO 292194, 2026-12-05), so receipted files
        # that main does not have yet also go out in one batch pull request.
        free = [path for path, where in sorted(filed.items()) if 'receipt' in where and '#' not in where and path not in tree]
        print(f'BATCH: {len(free)} receipted files are not on main and have no pull request of ours: '+' '.join(free))
    print(f'ON MAIN: compared {len(filed)} filed paths with upstream main; {len(lines)} need a change')
    sys.exit(3 if lines else 0)


if __name__ == '__main__':
    main()
