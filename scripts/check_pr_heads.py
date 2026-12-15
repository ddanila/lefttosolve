#!/usr/bin/env python3
"""Read the current heads and merge states of up to ten exact upstream PRs."""
import argparse
import json
import re
import sys
import time

import inventory
from on_main import UPSTREAM, blob_id, counted, gh_json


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('numbers', type=int, nargs='*')
    parser.add_argument('--parents', action='store_true',
                        help='check the ten oldest parent PRs with checked children, including deferred ones')
    parser.add_argument('--proof', metavar='PATH', help='also verify and count this exact proof at each head')
    parser.add_argument('--watch-seconds', type=int, help='with --parents, poll every 40 seconds until a '
                        'merge, closure, unavailable row or deadline (1–1800 seconds)')
    args = parser.parse_args()
    if args.watch_seconds is not None and (not args.parents or not 1 <= args.watch_seconds <= 1800):
        parser.error('--watch-seconds requires --parents and a duration from 1 to 1800 seconds')
    numbers = list(dict.fromkeys(args.numbers))
    parents = {}
    if args.parents:
        if numbers or args.proof:
            parser.error('--parents cannot be combined with PR numbers or --proof')
        parents = inventory.parent_queue(inventory.ROOT)
        numbers = list(parents)[:10]
        if len(parents) > 10:
            print(f'PR HEADS: checking oldest 10 of {len(parents)} parent PRs', file=sys.stderr)
        if not numbers:
            print('[]')
            return 0
    if not numbers or len(numbers) > 10 or any(number < 1 or number > 2147483647 for number in numbers):
        parser.error('provide one to ten valid PR numbers')
    if args.proof and not re.fullmatch(r"proofs/[A-Za-z0-9_.'-]+\.lean", args.proof):
        parser.error('provide one exact proofs/NAME.lean path')
    results = observe_until_change(numbers, args.proof, args.watch_seconds or 0)
    if args.parents:
        for row in results:
            row['checked_children'] = parents[row['number']]
            if row.get('state') in ('MERGED', 'CLOSED'):
                print(f"REVIEW {row['state'].lower()} parent #{row['number']}: verify main, checker and competition for "
                      + ', '.join(row['checked_children']), file=sys.stderr)
    print(json.dumps(results, indent=2))
    return 0 if all(row['available'] and row.get('proof_status') != 'unavailable'
                    for row in results) else 2


if __name__ == '__main__':
    raise SystemExit(main())
