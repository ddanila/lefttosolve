"""Compare signed submissions with local files, upstream main and public proof credit.

Give one receipt number or submission ID per batch. A number selects its whole batch.
For example, python3 scripts/check_receipts.py --bulk 159421 159522 159670 159770 160964

This only reads remote records. It never submits, signs, changes the inventory or
requests a credit replay. Exit 1 indicates an unavailable read or an item to review.
"""
import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

import on_main
import site_submit as site

OID = re.compile(r'[0-9a-f]{40}')
SHA256 = re.compile(r'[0-9a-f]{64}')
BATCH = re.compile(r'[0-9a-f]{24}')
NUMBER = re.compile(r'[1-9][0-9]{0,15}')


def obj(value):
    return value if isinstance(value, dict) else {}


def receipt(seq):
    row = site.reconciliation_json(f'{site.SITE}/r/{seq}', '--header', 'Accept: application/json')
    if type(obj(row).get('seq')) is not int or row['seq'] != int(seq):
        raise ValueError(f'no verified receipt #{seq}')
    return row


def read_batch(batch, handle):
    return read_submission(batch, handle)['receipts']


def read_submission(batch, handle):
    data = site.reconciliation_json(f'{site.SITE}/api/submissions/{batch}')
    batch_rows(data, batch, handle)
    return data


def batch_rows(data, batch, handle):
    """Validate a submission before using its receipts or account metadata."""
    if (not isinstance(data, dict) or data.get('id') != batch or data.get('state') != 'live'
            or data.get('handle') != handle or not isinstance(data.get('manifest'), str)
            or not isinstance(data.get('receipts'), list) or not data['receipts']):
        raise ValueError('no matching live submission')
    rows = data['receipts']
    if (type(data.get('accepted')) is not int or data['accepted'] != len(rows)
            or type(data.get('files')) is not int or data['files'] != len(rows) or data.get('rejected') != []):
        raise ValueError('partial submission, inspect the individual file decisions')
    lines = data['manifest'].splitlines()
    files = [line for line in lines if line.startswith('file ')]
    if lines[:2] != ['lefttosolve submission v1', 'handle ' + handle] or len(files) != len(rows):
        raise ValueError('unexpected submission manifest')
    seen = set()
    paths = set()
    for row in rows:
        if (not isinstance(row, dict) or type(row.get('seq')) is not int or row['seq'] <= 0
                or row.get('submission') != batch or row.get('handle') != handle
                or not isinstance(row.get('path'), str) or not site.ALLOWED.fullmatch(row['path'])
                or row['seq'] in seen or row['path'] in paths):
            raise ValueError('invalid or duplicate receipt identity')
        path = row['path']
        seen.add(row['seq'])
        paths.add(path)
        blob, digest = row.get('gitBlob'), row.get('sha256')
        if (not isinstance(blob, str) or not OID.fullmatch(blob)
                or not isinstance(digest, str) or not SHA256.fullmatch(digest)
                or f'file {path} {blob} {digest}' not in files):
            raise ValueError(f'receipt does not match submission manifest for {path}')
    return rows


def queue_priority(data):
    """The site reports the handle's current queue penalty even on old receipts."""
    info = obj(data.get('waste'))
    days, total, errors = (info.get(k) for k in ('windowDays', 'decided', 'wasted'))
    active = info.get('deprioritized')
    if (type(active) is not bool or any(type(n) is not int for n in (days, total, errors))
            or days <= 0 or not 0 <= errors <= total):
        return 'Account queue penalty data unavailable'
    state = 'active' if active else 'none'
    if active and isinstance(info.get('until'), str):
        try:
            end = dt.datetime.fromisoformat(info['until'].replace('Z', '+00:00'))
            if end.tzinfo is not None:
                state += f' until {end.astimezone(dt.timezone.utc):%Y-%m-%d %H:%M:%S} UTC'
        except ValueError:
            pass
    return (f'Account queue penalty {state}  {days}-day window  '
            f'{errors} Lean or lint errors in {total} counted decisions')


def graphql(fields):
    owner, name = on_main.UPSTREAM.split('/')
    query = f'{{repository(owner:"{owner}", name:"{name}"){{{fields}}}}}'
    answer = on_main.gh_json('graphql', fields=('-f', 'query=' + query), label='RECEIPTS')
    if not isinstance(answer, dict) or answer.get('errors') or not isinstance(answer.get('data'), dict):
        raise ValueError('upstream lookup unavailable')
    repo = answer['data'].get('repository')
    if not obj(repo):
        raise ValueError('upstream repository unavailable')
    return repo


def main_blobs(rows, *, git_head=False, git_repo=None):
    """Use one revision for every path even if main advances during the check."""
    paths = sorted({row['path'] for row in rows})
    if git_head:
        snapshot = on_main.native_main_tree(paths, git_repo=git_repo)
        if snapshot is None:
            raise ValueError('live upstream Git tree unavailable')
        rev, _, tree = snapshot
        if (not isinstance(rev, str) or not OID.fullmatch(rev) or not isinstance(tree, dict)
                or not tree.keys() <= set(paths)
                or any(not isinstance(oid, str) or not OID.fullmatch(oid) for oid in tree.values())):
            raise ValueError('invalid upstream Git tree')
        return rev, {path: tree.get(path) for path in paths}
    ref = graphql('ref(qualifiedName:"refs/heads/main"){target{oid}}')
    rev = obj(obj(ref.get('ref')).get('target')).get('oid')
    if not isinstance(rev, str) or not OID.fullmatch(rev):
        raise ValueError('cannot pin main')
    blobs = {}
    for start in range(0, len(paths), 20):
        group = paths[start:start + 20]
        fields = ' '.join(f'p{i}:object(expression:{json.dumps(rev + ":" + path)}){{__typename oid}}'
                          for i, path in enumerate(group))
        repo = graphql(fields)
        for i, path in enumerate(group):
            key = f'p{i}'
            node = repo.get(key)
            if key not in repo or (node is not None and
                                   (not isinstance(node, dict) or node.get('__typename') != 'Blob'
                                    or not OID.fullmatch(str(node.get('oid'))))):
                raise ValueError('incomplete upstream response')
            blobs[path] = node and node['oid']
    return rev, blobs


def public_solutions():
    """Fetch one complete snapshot. The site supplies asOf when its copy is delayed."""
    data = site.reconciliation_json(f'{site.SITE}/api/solved', '--compressed', timeout=60)
    rows = obj(data).get('solved')
    if (not isinstance(rows, list) or not rows or type(data.get('count')) is not int
            or len(rows) != data['count']):
        raise ValueError('incomplete public solutions list')
    index = {}
    for row in rows:
        key = obj(row).get('problem_id')
        if not isinstance(key, str) or not key or key in index:
            raise ValueError('invalid or duplicate public solution identity')
        index[key] = row
    if data.get('asOf'):
        print(f"Public solutions as of {site.clean(str(data['asOf']))}")
    return index


def solution(row, index=None):
    """Only credit the exact receipt. A different first solver can own the same path."""
    problem = Path(row['path']).stem
    closure = row['path'].startswith('reductions/')
    if index is None:
        data = site.reconciliation_json(f'{site.SITE}/api/problems/{problem}')
        if not isinstance(data, dict) or data.get('id') != problem or 'solution' not in data:
            raise ValueError('solution lookup unavailable')
        found = data['solution']
        if found is None and data.get('unread'):
            raise ValueError('solution records unavailable')
    else:
        # A reduction's closure record names its target, not its own R-number.
        if closure:
            problem = problem.rsplit('.R', 1)[0]
        data = {}
        found = index.get(problem)
    if found is None:
        return None, data
    url = f"{site.SITE}/r/{row['seq']}"
    if (not isinstance(found, dict) or found.get('problem_id') != problem or found.get('handle') != row['handle']
            or found.get('pr_url') not in (url, url + '#' + row['path'])
            or closure and (found.get('agent') != 'reduction' or found.get('polarity') != 'proof')):
        raise ValueError('the public solution does not identify this receipt')
    pts = found.get('points')
    if type(pts) is not int or pts < 0:
        raise ValueError('no readable score')
    return pts, data


def parent_window(row, data, parents):
    """Estimate the default hold only for a verified addition of the exact parent.

    tools/site_batch.sh held_due also considers newer statements and later reviews.
    A timestamp here is a lower bound, never a promise of credit.
    """
    step = re.fullmatch(r'proofs/(.+\.R[0-9]+)\.H[0-9]+\.lean', row['path'])
    if not step or data.get('reduction') not in (None, step[1]):
        return None
    path = f'reductions/{step[1]}.lean'
    link = str(data.get('reduction_pr') or '').split('#')[0]
    source = re.fullmatch(re.escape(site.SITE) + r'/r/([1-9][0-9]*)', link)
    pr = re.fullmatch(f'https://github.com/{on_main.UPSTREAM}/pull/([1-9][0-9]*)', link)
    # For steps awaiting registration, the site supplies a file link in place of a receipt.
    fallback = f'https://github.com/{on_main.UPSTREAM}/blob/main/{path}'
    if path in parents and (link in ('', fallback) or source and str(parents[path]['seq']) == source[1]):
        sha = parents[path]['landed']
    elif source:
        parent = receipt(source[1])
        if parent.get('state') != 'landed' or parent.get('path') != path:
            return None
        sha = parent.get('landed')
    elif pr:
        info = obj(graphql(f'pr:pullRequest(number:{pr[1]}){{merged mergeCommit{{oid}}}}').get('pr'))
        sha = obj(info.get('mergeCommit')).get('oid') if info.get('merged') is True else None
    else:
        return None
    if not isinstance(sha, str) or not OID.fullmatch(sha):
        return None
    repo = graphql(f'proof:object(oid:"{row["landed"]}"){{... on Commit{{committedDate}}}} '
                   f'commit:object(oid:"{sha}"){{... on Commit{{committedDate parents(first:1){{totalCount}}}}}} '
                   f'added:object(expression:"{sha}:{path}"){{__typename}} '
                   f'prior:object(expression:"{sha}^1:{path}"){{oid}}')
    commit = obj(repo.get('commit'))
    if (not obj(commit.get('parents')).get('totalCount') or repo.get('prior', False) is not None
            or obj(repo.get('added')).get('__typename') != 'Blob'):
        return None
    when = dt.datetime.fromisoformat(commit['committedDate'])
    landed = dt.datetime.fromisoformat(obj(repo.get('proof'))['committedDate'])
    if when.tzinfo is None or landed.tzinfo is None or not dt.timedelta() <= landed - when <= dt.timedelta(hours=48):
        return None
    return when.astimezone(dt.timezone.utc) + dt.timedelta(hours=48)


def matches(row, content):
    return (site.blob_sha(content) == row['gitBlob']
            and hashlib.sha256(content).hexdigest() == row['sha256'])


def superseded_by(row, rows, content):
    """Require both validated manifests, the new checkout and the original local Git blob."""
    if row.get('state') != 'rejected' or row.get('landed') or not row['path'].startswith('proofs/'):
        return None
    others = [r for r in rows.values() if r['path'] == row['path'] and r['seq'] != row['seq']]
    if len(others) != 1:
        return None
    new = others[0]
    if (new['seq'] <= row['seq'] or new['submission'] == row['submission'] or new['handle'] != row['handle']
            or new['gitBlob'] == row['gitBlob'] or new['sha256'] == row['sha256'] or not matches(new, content)):
        return None
    pending = new.get('state') in ('queued', 'claimed') and not new.get('landed')
    landed = new.get('state') == 'landed' and OID.fullmatch(str(new.get('landed')))
    if not (pending or landed):
        return None

    def cat(mode):
        return subprocess.check_output(
            ['git', '--no-lazy-fetch', '--no-replace-objects', 'cat-file', mode, row['gitBlob']],
            cwd=site.ROOT, stderr=subprocess.DEVNULL, timeout=5)

    try:
        if (0 < int(cat('-s')) <= 4 * 1024 * 1024 and cat('-t').strip() == b'blob'
                and matches(row, cat('blob'))):
            return new['seq']
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    return None


def check(refs, handle, *, bulk=False, git_head=False, git_repo=None):
    batches, rows = set(), {}
    review = False
    priority = None
    for ref in dict.fromkeys(refs):
        try:
            seq = int(ref) if NUMBER.fullmatch(ref) else None
            if seq in rows:
                continue
            locator = receipt(seq) if seq else None
            batch = str(locator.get('submission')).removeprefix('/api/submissions/') if locator else ref
            if not BATCH.fullmatch(batch):
                raise ValueError('expected a receipt number or submission ID')
            if batch in batches:
                if not seq:
                    continue
                raise ValueError('number missing from its submission')
            data = read_submission(batch, handle)
            incoming = {r['seq']: r for r in data['receipts']}
            if (seq and seq not in incoming) or rows.keys() & incoming.keys():
                raise ValueError('receipt number mismatch')
            if locator and any(locator.get(k) != incoming[seq][k] for k in ('path', 'handle')):
                raise ValueError('receipt and batch refer to different files or authors')
            batches.add(batch)
            rows.update(incoming)
            priority = queue_priority(data)
        except (OSError, ValueError) as error:
            print(f'REVIEW {ref}  {error}')
            review = True
    if priority:
        print(priority)
    # A rejected file can be replaced locally without changing its accepted siblings.
    matched = {}
    superseded = 0
    for n, row in rows.items():
        path = row['path']
        try:
            content = (site.ROOT / path).read_bytes()
            if not matches(row, content):
                later = superseded_by(row, rows, content)
                if later:
                    reason = site.clean(str(row.get('reason') or 'see receipt'), 200)
                    print(f'#{n} {path}  REJECTED  {reason}  superseded by #{later} (old bytes verified in Git)')
                    superseded += 1
                    continue
                raise ValueError('checked-out bytes differ from receipt')
        except (OSError, ValueError) as error:
            state = site.clean(str(row.get('state')), 30)
            print(f'#{n} {path}  REVIEW {state}  {error}')
            review = True
        else:
            matched[n] = row
    landed = [r for r in matched.values() if r.get('state') == 'landed'
              and OID.fullmatch(str(r.get('landed')))]
    blobs = {}
    if landed:
        try:
            rev, blobs = main_blobs(landed, git_head=git_head, git_repo=git_repo)
            print(f'Upstream main {rev}')
        except (OSError, ValueError) as error:
            print(f'REVIEW {error}')
            review = True
    parents = {row['path']: row for row in landed if row['path'].startswith('reductions/')
               and blobs.get(row['path']) == row['gitBlob'] and OID.fullmatch(str(row.get('landed')))}
    totals = Counter()
    index = None
    if bulk and blobs:
        try:
            index = public_solutions()
        except (OSError, ValueError) as error:
            print(f'REVIEW {error}')
            review = True
    for n, row in sorted(matched.items()):
        state, path = row.get('state'), row['path']
        prefix = f'#{n} {path}'
        if state in ('queued', 'claimed') and not row.get('landed'):
            totals['pending'] += 1
            reason = site.clean(str(row['reason']), 240) if row.get('reason') else ''
            print(f'{prefix}  {state}' + (f'  {reason}' if reason else ''))
        elif state == 'rejected':
            print(f"{prefix}  REJECTED  {site.clean(str(row.get('reason') or 'see receipt'), 200)}")
            review = True
        elif state != 'landed' or not OID.fullmatch(str(row.get('landed'))):
            print(f'{prefix}  REVIEW unexpected receipt state')
            review = True
        elif blobs.get(path) != row['gitBlob']:
            print(f'{prefix}  REVIEW site reports landed, identical file on main unconfirmed')
            review = True
        else:
            totals['main'] += 1
            status = f'{prefix}  on main'
            closure = bulk and path.startswith('reductions/')
            if not closure and not path.startswith('proofs/'):
                print(f'{status}  (supporting file)')
                continue
            if bulk and index is None:
                print(f'{status}  credit unavailable')
                continue
            try:
                points, data = solution(row, index)
                if closure:
                    status += '  (closure)'
                if points is not None:
                    totals['closures' if closure else 'records'] += 1
                    totals['bonus' if closure else 'points'] += points
                    print(f'{status}  {points} point' + ('' if points == 1 else 's'))
                elif bulk:
                    print(f'{status}  no entry in public list')
                else:
                    status += '  no solution record yet'
                    due = parent_window(row, data, parents)
                    print(status + (f'  (parent + 48 h ends {due:%Y-%m-%d %H:%M:%S} UTC)' if due else ''))
            except (OSError, ValueError, KeyError, TypeError) as error:
                print(f'{status}  REVIEW {error}')
                review = True
    summary = f"Receipts matched {len(matched)}  Pending {totals['pending']}  Verified on main {totals['main']}"
    if superseded:
        print(f'Superseded rejections {superseded}')
    if bulk and index is None:
        print(summary)
        return int(review)
    print(f"{summary}  Exact proof records {totals['records']}  Recorded proof points {totals['points']}")
    if bulk:
        print(f"Exact closure records {totals['closures']}  Recorded closure points {totals['bonus']}")
    return int(review)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('references', nargs='+', metavar='RECEIPT_OR_BATCH')
    parser.add_argument('--handle', default='ddanila')
    parser.add_argument('--bulk', action='store_true',
                        help='use one public solutions list, including closures, and skip parent date lookups')
    parser.add_argument('--git-head', action='store_true',
                        help='compare landed files to one live upstream main tree using native Git')
    parser.add_argument('--git-repo', type=Path,
                        help='reuse objects from this checkout when it contains the live upstream head')
    args = parser.parse_args()
    if args.git_repo and not args.git_head:
        parser.error('--git-repo requires --git-head')
    return check(args.references, args.handle, bulk=args.bulk, git_head=args.git_head,
                 git_repo=args.git_repo)


if __name__ == '__main__':
    sys.exit(main())
