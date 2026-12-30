#!/usr/bin/env python3
"""Compare held profile credits with public solutions and a pinned upstream tree.

Reads local snapshots only. Run with --help for the inputs. A complete
set of files or public records does not imply eligibility for payment.
"""
import argparse
import csv
import datetime as dt
import json
from pathlib import Path
import re
import sys
from collections import Counter

import on_main
import pipeline


STEP = re.compile(r'\.R[0-9]+\.H[0-9]+')
FIELDS = ('profile_utc', 'step_id', 'entry', 'held_points', 'public_source', 'public_handle',
          'root_record', 'missing_public_steps', 'missing_file_steps', 'status')


def root(step):
    return STEP.split(step, maxsplit=1)[0]


def held_rows(profile):
    rows = []
    seen = set()
    for row in profile:
        if row['view'] == 'awarded':
            continue
        key = row['target'], row['entry']
        step, entry = key
        if (row['view'] != 'held' or int(row['held']) <= 0 or int(row['awarded']) != 0
                or key in seen or not re.fullmatch(r'(?:pull|r)/[1-9][0-9]*', entry)
                or not re.fullmatch(r"[a-zA-Z0-9_'-]+(?:\.[a-zA-Z0-9_'-]+)*", root(step))
                or not re.fullmatch(r'(?:\.R[1-9]\d*\.H[1-9]\d*)+', step[len(root(step)):])):
            raise ValueError(f'Unexpected or duplicate held row for {key}')
        if dt.datetime.fromisoformat(row['profile_utc']).utcoffset() != dt.timedelta(0):
            raise ValueError(f'Expected a UTC timestamp for {key}')
        seen.add(key)
        rows.append(row)
    return rows


def public_index(data):
    rows = data['solved']
    by_id = {row['problem_id']: row for row in rows}
    totals = Counter(r['outcome'] for r in rows)
    if len(by_id) != len(rows) or len(rows) != data['count'] or totals != data['byOutcome']:
        raise ValueError('Incomplete or duplicate public solution records')
    return by_id


def routes(tree, folders, roots):
    """Match the blob of every relevant reduction before relying on its children."""
    missing = {}
    files = set()
    for path, oid in tree.items():
        name = path.partition('/')[2].removesuffix('.lean')
        if not path.endswith('.lean'):
            continue
        if path.startswith('proofs/') and root(name) in roots:
            files.add(name)
        elif path.startswith('reductions/') and root(name.rsplit('.', 1)[0]) in roots:
            missing[path] = oid
    groups = {}
    for folder in folders:
        branches, _, _ = pipeline.pinned_routes(missing, folder)
        for parent, alternatives in branches.items():
            for group in alternatives:
                red = group[0].rsplit('.', 1)[0]
                if (red.rsplit('.', 1)[0] != parent or red in groups
                        or any(k.rsplit('.', 1)[0] != red for k in group)):
                    raise ValueError(f'Inconsistent reduction {red}')
                groups[red] = tuple(sorted(group))
                del missing[f'reductions/{red}.lean']
        if not missing:
            break
    if missing:
        first = min(missing)
        raise ValueError(f'{len(missing)} missing, stale or unparsed reductions, including {first}')
    return groups, files


def complete_files(groups, files):
    covered = set(files)
    # A descendant always has a longer ID. Any fully proved alternative
    # covers its target. A direct proof never covers the target's children.
    for red in sorted(groups, key=len, reverse=True):
        if all(step in covered for step in groups[red]):
            covered.add(red.rsplit('.', 1)[0])
    return covered


def required(step, groups):
    """Follow the specific reductions used by this credit all the way up."""
    need = set()
    for match in STEP.finditer(step):
        child = step[:match.end()]
        red = child.rsplit('.', 1)[0]
        if child not in groups.get(red, ()):
            raise ValueError(f'No verified reduction for {child}')
        need.update(groups[red])
    return need


def source(record):
    if not record:
        return ''
    match = re.fullmatch(r'https://(?:github\.com/lefttosolve2/open-math-agents/(pull/[0-9]+)'
                         r'|lefttosolve\.com/(r/[0-9]+))(?:#.*)?', record['pr_url'])
    if not match:
        raise ValueError(f"Unknown source for {record['problem_id']}")
    return match[1] or match[2]


def compare(rows, public, groups, files):
    covered = complete_files(groups, files)
    proved = {k for k, v in public.items() if v['polarity'] == 'proof'}
    results = []
    used = set()
    for row in rows:
        step = row['target']
        need = required(step, groups)
        used.update(need)
        absent = need - covered
        missing = need - proved
        parent = public.get(root(step))
        if absent - missing or step not in covered:
            raise ValueError(f'Check the proof and site snapshots for {step}')
        if not missing:
            status = 'Public steps complete'
        elif not absent:
            status = 'Complete files'
        elif parent:
            status = 'Other route'
        else:
            status = 'Missing steps'
        record = public.get(step)
        results.append(dict(
            profile_utc=row['profile_utc'], step_id=step, entry=row['entry'],
            held_points=int(row['held']), status=status, public_source=source(record),
            public_handle=record['handle'] if record else '', root_record=source(parent),
            missing_public_steps=','.join(sorted(missing)),
            missing_file_steps=','.join(sorted(absent))))
    return sorted(results, key=lambda x: (x['profile_utc'], x['step_id'], x['entry'])), used


def run(args):
    with args.profile.open(encoding='utf-8', newline='') as f:
        rows = held_rows(csv.DictReader(f, delimiter='\t'))
    if args.date:
        rows = [r for r in rows if dt.datetime.fromisoformat(r['profile_utc']).date() == args.date]
    if not rows:
        raise ValueError('No matching held credits')
    roots = {root(r['target']) for r in rows}
    public = public_index(json.loads(args.solutions.read_bytes()))
    if not re.fullmatch('[a-f0-9]{40}', args.revision):
        raise ValueError('Use a full upstream commit hash')
    tree = on_main.snapshot_tree(args.repo, args.revision, ['proofs', 'reductions'])
    if not tree:
        raise ValueError('Pinned upstream tree unavailable locally')
    groups, files = routes(tree, [args.repo, *args.sources], roots)
    result, used = compare(rows, public, groups, files)
    missing_public = {i for row in result for i in row['missing_public_steps'].split(',') if i}
    missing_file = {i for row in result for i in row['missing_file_steps'].split(',') if i}
    direct = len(used & files)
    writer = csv.DictWriter(sys.stdout, fieldnames=FIELDS, delimiter='\t', lineterminator='\n')
    writer.writeheader()
    writer.writerows(result)
    print(f'{args.revision}  {len(roots)} roots, {len(groups)} reductions, '
          f'{len(files)} proof paths, {len(used)} required steps', file=sys.stderr)
    print(f'{len(used - missing_public)} public proof records, {direct} direct proofs, '
          f'{len(used - missing_file) - direct} completed by reductions, '
          f'{len(missing_file)} incomplete on main', file=sys.stderr)
    for status in sorted({r['status'] for r in result}):
        pts = [r['held_points'] for r in result if r['status'] == status]
        print(f'{status}  {len(pts)} entries, {sum(pts)} held points', file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile', type=Path, required=True,
                        help='profile TSV in the format of reviews/2026-12-29-profile.tsv')
    parser.add_argument('--solutions', type=Path, required=True, help='saved /api/solved response')
    parser.add_argument('--repo', type=Path, required=True, help='local upstream Git checkout')
    parser.add_argument('--revision', required=True, help='full upstream commit ID')
    parser.add_argument('--sources', type=Path, action='append', default=[],
                        help='additional tree with reductions/ to fill sparse checkouts')
    parser.add_argument('--date', type=dt.date.fromisoformat, help='UTC profile date in YYYY-MM-DD')
    try:
        run(parser.parse_args())
    except (OSError, KeyError, TypeError, ValueError, csv.Error) as exc:
        parser.exit(1, f'Held credit comparison stopped. {exc}\n')


if __name__ == '__main__':
    main()
