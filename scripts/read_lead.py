"""Read Lean inputs from the last pipeline snapshot, stopping remote reads on failure."""
import argparse
import binascii
import json
import re
import sys

import on_main
import pipeline


def read(paths, snapshot, directory, live=False):
    revision = snapshot.get('commit')
    if not isinstance(revision, str) or not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError('Run a live pipeline scan to pin a commit first')
    missing = False
    for path in dict.fromkeys(paths):
        sha = snapshot['inputs'].get(path)
        if not (pipeline.PATH.fullmatch(path) and isinstance(sha, str)
                and re.fullmatch('[0-9a-f]{40}', sha)):
            print(f'UNKNOWN {path}: absent from pinned inputs or invalid', file=sys.stderr)
            missing = True
            continue
        try:
            raw = (directory / path).read_bytes()
        except OSError:
            raw = None
        if raw is None or on_main.blob_id(raw) != sha:
            raw = on_main.fetch_blob(sha, pipeline.REPO, local_only=True)
        if raw is None and live:
            try:
                raw = on_main.fetch_blob(sha)
            except (binascii.Error, ValueError, TypeError):
                raw = None
            if raw is None or on_main.blob_id(raw) != sha:
                live = False
        if raw is None or on_main.blob_id(raw) != sha:
            print(f'UNKNOWN {path}: no verified bytes for {sha}', file=sys.stderr)
            missing = True
            continue
        print(f'-- {path} at {revision} blob {sha}')
        print(raw.decode('utf-8'))
    return int(missing)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+')
    parser.add_argument('--live', action='store_true', help='allow missing blob reads via guarded GitHub API')
    args = parser.parse_args()
    if len(args.paths) > 10:
        parser.error('inspect at most ten inputs at once')
    sys.exit(read(args.paths, json.loads(pipeline.CACHE.read_text()),
                  pipeline.ROOT / '.oma/upstream-lint', args.live))
