#!/usr/bin/env python3
"""Read the current heads and merge states of up to ten exact upstream PRs."""
import argparse
import json
import re
import sys

from on_main import UPSTREAM, gh_json


def query_for(numbers):
    owner, repo = UPSTREAM.split('/')
    pulls = []
    for number in numbers:
        pulls.append(f'''
          pr{number}: pullRequest(number: {number}) {{
            number state mergedAt headRefOid mergeCommit {{ oid }}
          }}''')
    return f'query {{ repository(owner: "{owner}", name: "{repo}") {{' + ''.join(pulls) + '} }'


def observations(response, numbers):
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
        yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('numbers', type=int, nargs='+')
    args = parser.parse_args()
    numbers = list(dict.fromkeys(args.numbers))
    if len(numbers) > 10 or any(number < 1 or number > 2147483647 for number in numbers):
        parser.error('provide one to ten valid PR numbers')
    response = gh_json('graphql', fields=('-f', 'query=' + query_for(numbers)), label='PR HEADS')
    if response and response.get('errors'):
        for error in response['errors']:
            print(f"PR HEADS: {error.get('message', 'GraphQL error')}", file=sys.stderr)
    results = list(observations(response, numbers))
    print(json.dumps(results, indent=2))
    return 0 if all(row['available'] for row in results) else 2


if __name__ == '__main__':
    raise SystemExit(main())
