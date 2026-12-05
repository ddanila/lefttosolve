#!/usr/bin/env python3
"""Use already verified certificates to count covered outside-pattern orbits."""
import argparse
import gzip
import json
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('canonicalizer', type=Path, help='compiled canonicalize-outside-patterns')
    parser.add_argument('--pending', action='store_true', help='emit one unsolved representative per orbit')
    args = parser.parse_args()
    patterns = [' '.join(line.split()) for line in sys.stdin if line.strip()]
    directory = Path(__file__).resolve().parent
    known = set(json.loads((directory/'cost-three-charges.json').read_text()))
    for filename in ('cost-three-small-profiles.txt', 'cost-three-pruned-profiles.txt'):
        known.update(' '.join(line.split()) for line in (directory/filename).read_text().splitlines())
    with gzip.open(directory/'cost-three-branches.json.gz', 'rt', encoding='utf-8') as stream:
        known.update(json.load(stream))
    unique = set(patterns)
    if len(patterns) != 2080 or len(unique) != len(patterns) or not known <= unique:
        parser.error('expected the complete cost-three pattern stream')
    keys = subprocess.run([str(args.canonicalizer.resolve())], input='\n'.join(patterns),
                          capture_output=True, text=True, check=True).stdout.splitlines()
    if len(keys) != len(patterns):
        raise ValueError('canonicalizer returned an incorrect number of keys')
    covered = {key for pattern, key in zip(patterns, keys) if pattern in known}
    pending = {}
    for pattern, key in zip(patterns, keys):
        if key not in covered:
            pending.setdefault(key, pattern)
    if args.pending:
        print('\n'.join(pending.values()))
    else:
        raw = sum(key in covered for key in keys)
        print(f'{len(covered)} of {len(set(keys))} equivalence classes covered '
              f'({raw} of {len(patterns)} enumeration records)')
        print(f'{len(pending)} classes still need certificates')


if __name__ == '__main__':
    main()
