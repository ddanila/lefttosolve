"""Replay the December 29 account totals from the tables and the saved Git history.

Run from anywhere inside a complete checkout. This script makes no network requests.
The optional --receipts option expects the public API responses, not a signing key.
"""
import argparse
import csv
import datetime as dt
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = '1bb917753c2906e8e5b10c161efccf984cf27e59'
LAST = 172710
HEAD = 'bb38f5f4340173a844484ca472269a58aebc67bc4482e22e249bda5641812ab4'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(name):
    with (HERE / f'2026-12-29-{name}.tsv').open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def check_log(folder, receipts):
    """Check each r1 entry in order, through the published snapshot head."""
    expected = {int(r['receipt']): r for r in receipts}
    previous, count = '0' * 64, 0
    for start in range(0, LAST, 1000):
        page = json.loads((folder / f'log{start}').read_bytes())['receipts']
        n = min(1000, LAST - start)
        require(len(page) >= n, f'incomplete page after {start}')
        for row in page[:n]:
            count += 1
            line = row['line']
            tag, seq, stamp, handle, path, blob, sha, batch, _, prev = line.split(' ')
            require((tag, seq, row['seq'], prev) == ('r1', str(count), count, previous),
                    f'broken link at {count}')
            previous = hashlib.sha256(line.encode()).hexdigest()
            require(previous == row['entryHash'], f'wrong digest at {count}')
            if handle.lower() == 'ddanila':
                r = expected.pop(count)
                values = (r['received_at'], r['path'], r['blob'], r['sha256'], r['submission'], r['entry_hash'])
                require(values == (stamp, path, blob, sha, batch, previous), f'different receipt {count}')
    require((count, previous, expected) == (LAST, HEAD, {}), 'head or account coverage mismatch')
    print(f'Public receipt log matches through #{count}')


def verify_files(receipts):
    """Recompute both file digests from the checked-in bytes at the time of this review."""
    commands = []
    for r in receipts:
        rev = r['prior_local_commit']
        require((rev == '-') == (r['local_match'] == 'True'), r['receipt'])
        if rev == '-':
            rev = BASE
        require(re.fullmatch('[a-f0-9]{40}', rev), rev)
        path = r['path']
        require(re.fullmatch(r"(?:proofs|reductions)/[A-Za-z0-9_.'-]+\.lean", path), path)
        commands.append(f'{rev}:{path}\n')
    # Ask Git for the file bytes in receipt order in a single process.
    result = subprocess.run(['git', '--no-lazy-fetch', 'cat-file', '--batch'],
                            cwd=HERE, input=''.join(commands).encode(), stdout=subprocess.PIPE, check=True)
    data = result.stdout
    offset = 0
    for r in receipts:
        end = data.index(b'\n', offset)
        oid, kind, size = data[offset:end].split()
        offset = end + 1
        body = data[offset:offset + int(size)]
        offset += int(size) + 1
        git_id = hashlib.sha1(b'blob ' + size + b'\0' + body).hexdigest()
        require(kind == b'blob' and git_id == r['blob'] == oid.decode(), r['receipt'])
        require(hashlib.sha256(body).hexdigest() == r['sha256'], r['receipt'])
    require(offset == len(data), 'unexpected Git output')
    print(f'Both file digests match for all {len(receipts)} receipts')


def compare(prs, receipts):
    states, merged, open_prs, points = {}, {}, {}, {}

    def add_credit(row, source):
        if row['record'] == 'exact':
            key = row['target']
            require(key not in points and row['source'] == source, key)
            points[key] = int(row['points'])
        else:
            require(row['points'] == '-', row['target'])

    for p in prs:
        key, path = p['pr'], p['pr_path']
        require(states.setdefault(key, p['state']) == p['state'], key)
        if p['state'] == 'MERGED':
            require(p['head_blob'] == p['merge_blob'] != '-' and path not in merged, key)
            require(p['main_blob'] != '-' and
                    (p['upstream'] == 'match') == (p['merge_blob'] == p['main_blob']), path)
            merged[path] = key, p['merge_blob']
        elif p['state'] == 'OPEN':
            open_prs[path] = key, p['head_blob']
        add_credit(p, 'pull/' + key)
    require(len(prs) == 395 and len(merged) == 309, 'PR files')
    require(Counter(states.values()) == dict(MERGED=309, CLOSED=38, OPEN=10), 'PR states')
    missing = {p['pr'] for p in prs if p['state'] != 'CLOSED' and p['history'] == '-'}
    require(missing == {'281305', '301658'}, 'profile omissions')
    require(len({r['receipt'] for r in receipts}) == len(receipts) == 387, 'receipt numbers')
    require(len({r['submission'] for r in receipts}) == 323, 'batch count')
    outcomes, landed, duplicates = Counter(), set(), set()
    for r in receipts:
        path, blob, state = r['path'], r['blob'], r['state']
        expected = 'absent' if r['main_blob'] == '-' else 'match' if blob == r['main_blob'] else 'changed'
        require(r['current'] == expected, path)
        same = merged.get(path) == (r['pr'], blob)
        require(same == (r['pr_match'] == 'True'), r['receipt'])
        require((r['landing'] != '-') == (state == 'landed'), r['receipt'])
        if state == 'landed':
            require(path not in merged and path not in landed, path)
            landed.add(path)
            outcome = state
        elif state == 'queued':
            outcome = state
        else:
            require(state == 'rejected', r['receipt'])
            if same:
                duplicates.add(path)
                outcome = 'matched PR'
            elif path in open_prs:
                require(open_prs[path] == (r['pr'], blob), path)
                outcome = 'open PR'
            elif blob == r['main_blob']:
                outcome = 'same on main'
            else:
                require(r['main_blob'] != '-', path)
                outcome = 'other bytes'
        require(outcome == r['outcome'], r['receipt'])
        outcomes[outcome] += 1
        add_credit(r, 'r/' + r['receipt'])
    require(outcomes == {'landed': 154, 'queued': 11, 'matched PR': 183, 'open PR': 10,
                         'same on main': 1, 'other bytes': 28}, 'receipt outcomes')
    require(len(landed | duplicates) == 337, 'matched receipts')
    require(len(points) == 157 and sum(points.values()) == 2004, 'public solution records')
    print(f'{len(merged) + len(landed)} distinct landed files across both channels')
    print(f'{len(landed | duplicates)} exact receipt matches via our own submissions')
    print(f'{len(points)} public solution records with {sum(points.values()):,} awarded points')


def check_steps(steps, receipts):
    cutoff = dt.datetime.fromisoformat('2026-12-29T06:42:43Z')
    gaps = {r['receipt']: r for r in receipts
            if r['state'] == 'landed' and r['path'].startswith('proofs/')
            and r['record'] == 'unlisted' and re.search(r'\.R\d+\.H\d+\.lean$', r['path'])}
    require(len(steps) == len(gaps) == 109, 'missing records')
    parents = {}
    counts = Counter()
    for s in steps:
        r = gaps.pop(s['receipt'])
        require(s['step'] == r['target'] and s['upstream'] == r['current'], s['receipt'])
        parent = s['step'].rsplit('.H', 1)[0]
        source = (s['parent_source'], s['parent_commit'], s['parent_added'])
        require(parents.setdefault(parent, source) == source, parent)
        added = dt.datetime.fromisoformat(s['parent_added'])
        landed = dt.datetime.fromisoformat(r['landed_at'])
        require(s['landed_at'] == r['landed_at'] and added <= landed, s['step'])
        due = added + dt.timedelta(hours=48)
        require(due == dt.datetime.fromisoformat(s['parent_plus_48h']), parent)
        status = 'older parent' if due < landed else 'elapsed' if due < cutoff else 'waiting'
        require(status == s['at_snapshot'], s['receipt'])
        counts[status, s['registered_at'] != '-'] += 1
    require(not gaps and len(parents) == 75, 'step coverage')
    require(counts == {('elapsed', False): 8, ('elapsed', True): 66,
                       ('waiting', False): 21, ('waiting', True): 14}, 'window and registration totals')
    print(f'{len(steps)} step proofs across {len(parents)} reductions')
    print(sum(v for (status, _), v in counts.items() if status != 'waiting'),
          'past the initial window or outside it at landing')


def check_sweeps(passes, report):
    """Match the logged counters against every job in the account review."""
    jobs = {}
    pattern = (r'^\| \[(\d+)\]\(https://github\.com/lefttosolve2/open-math-agents/actions/runs/'
               r'\1/job/(\d+)\) \| Dec \d{2} \d{2}:\d{2} \| ([\d |]+)\|$')
    for run, job, values in re.findall(pattern, report, re.MULTILINE):
        counts = [int(x) for x in values.split('|')]
        require(len(counts) == 6 and (run, job) not in jobs, job)
        jobs[run, job] = counts
    require(len(jobs) == 13 and len(passes) == 33, 'workflow counts')
    actual = {key: Counter() for key in jobs}
    fields = ('ok', 'held', 'owed', 'refused', 'withheld')
    previous = dt.datetime.fromisoformat('2026-12-27T03:00:00+00:00')
    for row in passes:
        key = row['run'], row['job']
        require(key in actual and set(row) == {'run', 'job', 'completed', *fields}, key)
        t = dt.datetime.fromisoformat(row['completed'])
        require(previous < t <= dt.datetime.fromisoformat('2026-12-29T09:10:00+00:00'), t)
        previous = t
        counts = {field: int(row[field]) for field in fields}
        require(min(counts.values()) >= 0 and sum(counts.values()) == 200, row)
        actual[key].update(counts)
        actual[key]['passes'] += 1
    total = Counter()
    for key, counts in actual.items():
        require([counts[f] for f in ('passes', *fields)] == jobs[key], key)
        total.update(counts)
    require(total == dict(passes=33, ok=2755, held=1101, owed=2640, refused=93, withheld=11),
            'sweep totals')
    print(f'{len(jobs)} credit jobs, {len(passes)} full passes, {200 * len(passes)} attempts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipts', type=Path, help='directory of log0, log1000, ... from /api/receipts')
    args = parser.parse_args()
    saved = table('receipts')
    compare(table('prs'), saved)
    check_steps(table('steps'), saved)
    check_sweeps(table('sweeps'), (HERE / '2026-12-29-account.md').read_text(encoding='utf-8'))
    verify_files(saved)
    if args.receipts:
        check_log(args.receipts, saved)
