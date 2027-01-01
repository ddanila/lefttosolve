#!/usr/bin/env python3
"""Read the current heads and merge states of up to ten exact upstream PRs."""
import argparse
import json
import re
import sys
import time

import inventory
import pipeline
from on_main import UPSTREAM, blob_id, bounded_read, counted, gh_json


def query_for(numbers, proof=None):
    owner, repo = UPSTREAM.split('/')
    proof_fields = ''
    if proof:
        proof_fields = f"""
            headRef {{ target {{ oid ... on Commit {{
              file(path: {json.dumps(proof)}) {{
                oid object {{ ... on Blob {{ oid text isBinary isTruncated }} }}
              }}
            }} }} }}
        """
    pulls = []
    for number in numbers:
        pulls.append(f'''
          pr{number}: pullRequest(number: {number}) {{
            number state mergedAt headRefOid mergeCommit {{ oid }}{proof_fields}
          }}''')
    return f'query {{ repository(owner: "{owner}", name: "{repo}") {{' + ''.join(pulls) + '} }'


def proof_at_head(pull, head, errors, number):
    if any(not (path := error.get('path')) or f'pr{number}' in path for error in errors):
        return {'proof_status': 'unavailable'}
    target = (pull.get('headRef') or {}).get('target') or {}
    if target.get('oid') != head or 'file' not in target:
        return {'proof_status': 'unavailable'}
    file = target['file']
    if file is None:
        return {'proof_status': 'absent'}
    blob = file.get('object') or {}
    oid, content = blob.get('oid'), blob.get('text')
    if (blob.get('isBinary') is False and blob.get('isTruncated') is False
            and isinstance(content, str) and oid == file.get('oid')
            and oid == blob_id(content.encode('utf-8'))):
        return {'proof_status': 'verified', 'proof_blob': oid, 'proof_length_estimate': counted(content)}
    return {'proof_status': 'unavailable'}


def observations(response, numbers, proof=None):
    response = response or {}
    repository = (response.get('data') or {}).get('repository') or {}
    for number in numbers:
        result = {'number': number, 'available': False}
        pull = repository.get(f'pr{number}') or {}
        head = pull.get('headRefOid') or ''
        state = pull.get('state')
        if (pull.get('number') == number and re.fullmatch(r'[0-9a-f]{40}', head)
                and state in {'OPEN', 'CLOSED', 'MERGED'}):
            result.update(available=True, head=head, state=state,
                          merged_at=pull.get('mergedAt'),
                          merge_commit=(pull.get('mergeCommit') or {}).get('oid'))
        if proof:
            result.update(proof_at_head(pull, head, response.get('errors') or [], number)
                          if result['available'] else {'proof_status': 'unavailable'})
        yield result


def observe_until_change(numbers, proof, seconds):
    """Poll a fixed selection. A missing row is not evidence that a parent is open."""
    deadline = time.monotonic() + seconds
    while True:
        response = gh_json('graphql', fields=('-f', 'query=' + query_for(numbers, proof)), label='PR HEADS')
        if response and response.get('errors'):
            for error in response['errors']:
                print(f"PR HEADS: {error.get('message', 'GraphQL error')}", file=sys.stderr)
        results = list(observations(response, numbers, proof))
        if not seconds or any(row.get('state') != 'OPEN' for row in results):
            return results
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return results
        time.sleep(min(40, remaining))


def advertised(repository, refs):
    """Only trust an exact, unambiguous ref and a full commit ID."""
    if not refs:
        return {}
    raw = bounded_read(['git', 'ls-remote', '--refs', f'https://github.com/{repository}.git',
                        *sorted(refs)], timeout=15)
    tips = {}
    for line in (raw or b'').decode('utf-8', errors='replace').splitlines():
        sha, _, ref = line.partition('\t')
        if ref in refs:
            tips[ref] = sha if ref not in tips and re.fullmatch('[0-9a-f]{40}', sha) else None
    return tips


def compare_fork(owner, numbers, records):
    """Compare Git advertisements only. Branch naming is a convention, not ownership evidence."""
    pulls = {n: f'refs/pull/{n}/head' for n in numbers}
    branches = {}
    for path, item in records.items():
        n = item.get('pr')
        if n in pulls and item['stage'] == 'waiting':
            branches.setdefault(n, []).append(path.split('/')[1][:-5])
    upstream = advertised(UPSTREAM, set(pulls.values()))
    candidates = {n: [f'refs/heads/oma/{ids[0]}-{suffix}' for suffix in ('single', 'refile', 'proof')]
                  for n, ids in branches.items() if len(ids) == 1}
    fork = advertised(owner + '/' + UPSTREAM.split('/')[1],
                      {ref for refs in candidates.values() for ref in refs})
    for n in numbers:
        present = [ref for ref in candidates.get(n, []) if ref in fork]
        branch = present[0] if len(present) == 1 else None
        head, tip = upstream.get(pulls[n]), fork.get(branch)
        comparison = 'unknown' if not head or not tip else 'match' if head == tip else 'different'
        yield dict(number=n, pull_head=head, expected_branch=branch,
                   fork_head=tip, comparison=comparison)


REVIEW_PATHS = pipeline.REVIEW[:2]


def statement_hold(row, pull, main, cache):
    """Apply the merger's flagged_hold test to a single new proof, never to its PR's review files."""
    skip = {'flag_hold': 'not_applicable'}
    unknown = {'flag_hold': 'unknown'}
    path = row['path']
    if not path.startswith('proofs/') or row.get('state') in ('MERGED', 'CLOSED'):
        return skip
    if row.get('state') != 'OPEN' or row['main_file'] not in ('match', 'different', 'absent'):
        return unknown
    if row['main_file'] != 'absent':
        return skip  # the flag cannot block a replacement
    files = pull.get('files') or {}
    if (row['head_file'] not in ('match', 'different') or pull.get('baseRefName') != 'main'
            or pull.get('changedFiles') != 1 or files.get('totalCount') != 1
            or files.get('nodes') != [{'path': path, 'changeType': 'ADDED'}]):
        return unknown
    reviews = [main.get(f'review{i}') for i in range(len(REVIEW_PATHS))]
    if not all(isinstance(item, dict) for item in reviews):
        return unknown
    pair = tuple(item.get('oid') for item in reviews)
    if not all(isinstance(oid, str) and re.fullmatch('[0-9a-f]{40}', oid) for oid in pair):
        return unknown
    if pair not in cache:
        tree = dict(zip(REVIEW_PATHS, pair))
        records, missing = pipeline.review_records(tree, inventory.ROOT, revision=row['main'])
        flags = [records.get(name, {}).get('flagged') for name in REVIEW_PATHS]
        cache[pair] = flags if not missing and all(isinstance(f, dict) for f in flags) else None
    if cache[pair] is None:
        return unknown
    problem = path.removeprefix('proofs/').removesuffix('.lean')
    for source, oid, flags in zip(REVIEW_PATHS, pair, cache[pair]):
        if problem in flags:  # the upstream check tests key presence, even for an empty value
            entry = flags[problem]
            result = dict(flag_hold='held', flag_source=source, flag_blob=oid)
            if isinstance(entry, dict):
                for field in ('date', 'reason'):
                    if isinstance(entry.get(field), str):
                        result['flag_' + field] = ' '.join(entry[field].split())[:600]
            return result
    return {'flag_hold': 'no_flag'}


def audit_heads(numbers, paths, *, holds=False):
    """Check up to three files per request. Never infer absence from an API error."""
    owner, repo = UPSTREAM.split('/')
    cache = {}
    changes = '''baseRefName changedFiles
              files(first:1) { totalCount nodes { path changeType } }''' if holds else ''
    for start in range(0, len(numbers), 3):
        group = numbers[start:start+3]
        pulls, files = [], []
        if holds:
            # Commit.file rejects individual files above 10 MB, even for an oid.
            # Read the small content directory at the same commit as the proofs.
            files.append('content:file(path:"content") { object { ... on Tree { entries { name oid } } } }')
        for n in group:
            path = json.dumps(paths[n])
            pulls.append(f'''pr{n}:pullRequest(number:{n}) {{
              number state mergedAt headRefOid mergeCommit {{ oid }} {changes}
              commits(last:1) {{ nodes {{ commit {{ oid
                file(path:{path}) {{ oid }}
                statusCheckRollup {{ state }}
              }} }} }}
            }}''')
            files.append(f'f{n}:file(path:{path}) {{ oid }}')
        query = f'''query {{ repository(owner:"{owner}",name:"{repo}") {{
          {" ".join(pulls)}
          ref(qualifiedName:"refs/heads/main") {{ target {{ oid ... on Commit {{
            {" ".join(files)}
          }} }} }}
        }} }}'''
        response = gh_json('graphql', fields=('-f', 'query=' + query), label='PR AUDIT') or {}
        repo_data = (response.get('data') or {}).get('repository') or {}
        main = (repo_data.get('ref') or {}).get('target') or {}
        if holds:
            directory = (main.get('content') or {}).get('object') or {}
            entries = directory.get('entries') or []
            for i, path in enumerate(REVIEW_PATHS):
                matches = [item for item in entries if isinstance(item, dict)
                           and 'content/' + str(item.get('name')) == path]
                main[f'review{i}'] = matches[0] if len(matches) == 1 else None
        for row in observations(response, group):
            n = row['number']
            path = paths[n]
            row.update(path=path, head_file='unknown', main_file='unknown', ci='unknown')
            if holds:
                row['flag_hold'] = 'unknown'
            errors = response.get('errors') or []
            # Commit.file reports a missing path as a field-level NOT_FOUND.
            missing = {f'f{i}' for i in group if f'f{i}' in main and main[f'f{i}'] is None}
            if not row['available'] or any(
                    e.get('type') != 'NOT_FOUND' or
                    e.get('path') not in [['repository', 'ref', 'target', key] for key in missing]
                    for e in errors):
                yield row
                continue
            try:
                local = blob_id((inventory.ROOT / path).read_bytes())
            except OSError as error:
                print(f'PR AUDIT: {error}', file=sys.stderr)
                yield row
                continue
            nodes = (repo_data[f'pr{n}'].get('commits') or {}).get('nodes') or []
            head = ((nodes[0] or {}).get('commit') or {}) if len(nodes) == 1 else {}
            if head.get('oid') == row['head']:
                row['head_file'] = file_status(head, 'file', local)
                row['ci'] = (head.get('statusCheckRollup') or {}).get('state') or 'unknown'
            if re.fullmatch('[0-9a-f]{40}', main.get('oid') or ''):
                row['main'] = main['oid']
                row['main_file'] = file_status(main, f'f{n}', local)
            if holds:
                row.update(statement_hold(row, repo_data[f'pr{n}'], main, cache))
            yield row


def file_status(commit, field, local):
    if field not in commit:
        return 'unknown'
    if commit[field] is None:
        return 'absent'
    oid = commit[field].get('oid')
    if not re.fullmatch('[0-9a-f]{40}', oid or ''):
        return 'unknown'
    return 'match' if oid == local else 'different'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('numbers', type=int, nargs='*')
    parser.add_argument('--parents', action='store_true',
                        help='check the ten oldest parent PRs with checked children, including deferred ones')
    parser.add_argument('--parent-page', type=int, help='select a page of ten parents, starting at 1')
    parser.add_argument('--proof', metavar='PATH', help='also verify and count this exact proof at each head')
    parser.add_argument('--watch-seconds', type=int, help='with --parents, poll every 40 seconds until a '
                        'merge, closure, unavailable row or deadline (1–1800 seconds)')
    parser.add_argument('--compare-fork', metavar='OWNER',
                        help='compare Git refs only, without checking PR state or CI')
    parser.add_argument('--audit', action='store_true',
                        help='compare tracked files and CI in groups of three, excluding external parents')
    parser.add_argument('--holds', action='store_true',
                        help='with --audit, check the two statement flag lists on the same main revision')
    args = parser.parse_args()
    if args.holds and not args.audit:
        parser.error('--holds requires --audit')
    if args.audit and (args.proof or args.compare_fork or args.watch_seconds):
        parser.error('--audit cannot be combined with --proof, --compare-fork or --watch-seconds')
    if args.compare_fork is not None:
        if not re.fullmatch('[A-Za-z0-9][A-Za-z0-9-]{0,38}', args.compare_fork):
            parser.error('expected a GitHub owner name')
        if args.proof or args.watch_seconds is not None:
            parser.error('--compare-fork cannot verify proof bytes or watch PR state')
    if args.watch_seconds is not None and (not args.parents or not 1 <= args.watch_seconds <= 1800):
        parser.error('--watch-seconds requires --parents and a duration from 1 to 1800 seconds')
    if args.parent_page is not None and (not args.parents or args.parent_page < 1):
        parser.error('--parent-page requires --parents and a positive page number')
    numbers = list(dict.fromkeys(args.numbers))
    parents = {}
    if args.parents:
        if numbers or args.proof:
            parser.error('--parents cannot be combined with PR numbers or --proof')
        parents = inventory.parent_queue(inventory.ROOT, include_external=not (args.compare_fork or args.audit))
        page = args.parent_page or 1
        start = (page - 1) * 10
        numbers = list(parents)[start:start + 10]
        if len(parents) > 10:
            print(f'PR HEADS: checking page {page} of {(len(parents)+9)//10} ({len(parents)} parent PRs)', file=sys.stderr)
        if not numbers:
            print('[]')
            return 0
    if not numbers or len(numbers) > 10 or any(number < 1 or number > 2147483647 for number in numbers):
        parser.error('provide one to ten valid PR numbers')
    if args.proof and not re.fullmatch(r"proofs/[A-Za-z0-9_.'-]+\.lean", args.proof):
        parser.error('provide one exact proofs/NAME.lean path')
    if args.compare_fork:
        rows = list(compare_fork(args.compare_fork, numbers, inventory.read(inventory.ROOT)))
        print(json.dumps(rows, indent=2))
        return 0 if all(row['comparison'] == 'match' for row in rows) else 2
    if args.audit:
        records = inventory.read(inventory.ROOT)
        paths = {}
        for n in numbers:
            matches = [p for p, r in records.items() if r.get('pr') == n]
            if len(matches) != 1 or not re.fullmatch(r"(?:proofs|reductions)/[A-Za-z0-9_.'-]+[.]lean", matches[0]):
                parser.error(f'expected one tracked Lean file for #{n}')
            paths[n] = matches[0]
        results = list(audit_heads(numbers, paths, holds=args.holds))
    else:
        results = observe_until_change(numbers, args.proof, args.watch_seconds or 0)
    if args.parents:
        for row in results:
            row['checked_children'] = parents[row['number']]
            if row.get('state') in ('MERGED', 'CLOSED'):
                print(f"REVIEW {row['state'].lower()} parent #{row['number']}: verify main, checker and competition for "
                      + ', '.join(row['checked_children']), file=sys.stderr)
    print(json.dumps(results, indent=2))
    if args.audit and any('unknown' in (r['head_file'], r['main_file'], r['ci'], r.get('flag_hold'))
                          for r in results):
        return 2
    return 0 if all(row['available'] and row.get('proof_status') != 'unavailable'
                    for row in results) else 2


if __name__ == '__main__':
    raise SystemExit(main())
