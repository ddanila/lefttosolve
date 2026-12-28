"""Read upstream's shared file map as a source of PR numbers for live inspection."""
import re
import sys
from pathlib import Path

import on_main


def parse(data, at):
    """Verify the manifest and reject ambiguous or partial rows."""
    meta = re.fullmatch(rb'map at (\d+) read (\d+) nohead (\d+) files (\d+)\n', data['meta'])
    if not meta or int(meta[1]) != at:
        raise ValueError('inconsistent batch timestamp')
    listing = {}
    missing = set()
    for key, pattern, count in (
        ('read', rb'([1-9]\d*) [0-9a-f]{40}', int(meta[2])),
        ('nohead', rb'([1-9]\d*)', int(meta[3])),
        ('files', rb'([1-9]\d*)\t([^\t]+)', int(meta[4])),
    ):
        rows = data[key].splitlines()
        if len(rows) != count:
            raise ValueError('truncated batch list')
        for line in rows:
            match = re.fullmatch(pattern, line)
            if not match:
                raise ValueError('invalid batch entry')
            number = int(match[1])
            if key == 'files':
                path = match[2].decode()
                if number not in listing or path in listing[number]:
                    raise ValueError('unexpected batch path')
                listing[number].add(path)
            elif number in listing or number in missing:
                raise ValueError('duplicate batch number')
            elif key == 'read':
                listing[number] = set()
            else:
                missing.add(number)
    return listing


def load(cache: Path, now: int):
    """Pin one advertised commit. Verify every blob, including cached bytes."""
    repo = 'repos/' + on_main.UPSTREAM + '/git/'
    refs = on_main.gh_json(repo + 'matching-refs/tags/oma-open-batches/map',
                           timeout=6, label='BATCH MAP')
    try:
        pins = {}
        for row in refs or []:
            match = re.fullmatch(r'refs/tags/oma-open-batches/map/([1-9]\d{8,10})', row['ref'])
            if match and int(match[1]) <= now + 60 and row['object']['type'] == 'commit':
                sha = row['object']['sha']
                if re.fullmatch(r'[0-9a-f]{40}', sha):
                    pins[int(match[1])] = sha
        if not pins:
            return None
        at = max(pins)
        rev = pins[at]
        tree = on_main.gh_json(repo + 'trees/' + rev, timeout=6, label='BATCH MAP')
        if not tree or tree['truncated'] is not False or tree['sha'] != rev:
            return None
        files = {}
        for row in tree['tree']:
            if (row['type'] != 'blob' or row['mode'] != '100644' or row['path'] in files
                    or not re.fullmatch('[0-9a-f]{40}', row['sha'])):
                return None
            files[row['path']] = row['sha']
        if set(files) != {'read', 'files', 'meta', 'nohead'}:
            return None
        data, needed = {}, {}
        for name, sha in files.items():
            try:
                raw = (cache / sha).read_bytes()
            except OSError:
                raw = None
            if raw is not None and on_main.blob_id(raw) == sha:
                data[name] = raw
            else:
                needed[name] = sha
        if needed:
            blobs = on_main.pinned_raw_blobs(rev, needed)
            for name, sha in needed.items():
                if not blobs or on_main.blob_id(blobs[sha]) != sha:
                    return None
                data[name] = blobs[sha]
                try:
                    cache.mkdir(parents=True, exist_ok=True)
                    (cache / sha).write_bytes(data[name])
                except OSError as exc:
                    print(f'Batch map cache write skipped: {exc}', file=sys.stderr)
        return parse(data, at)
    except (ValueError, KeyError, TypeError):
        return None
