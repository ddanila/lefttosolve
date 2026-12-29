"""One authoritative filing ledger. Render legacy sections for existing readers."""
import argparse
import datetime as dt
import fcntl
import hashlib
import json
import re
from pathlib import Path

import pace

ROOT = Path(__file__).resolve().parents[1]
FILE = 'filings.json'
UPSTREAM = 'https://github.com/lefttosolve2/open-math-agents/pull/'
FIELDS = {'waiting': 'Waiting on the platform', 'checked': 'Checked, not filed'}


def validate_parent(path, item):
    number = item.get('parent_pr')
    if number is None:
        return
    target = item.get('prerequisite') or ''
    if (type(number) is not int or not 1 <= number <= 2147483647
            or not re.fullmatch(r"reductions/[\w.'-]+\.R[0-9]+\.lean", target)
            or not Path(path).stem.startswith(Path(target).stem + '.H')):
        raise ValueError(f'Invalid external parent PR or prerequisite for {path}')


def read(root):
    data = json.loads((root / FILE).read_text())
    for path, item in data.items():
        if not re.fullmatch(r"(?:proofs|reductions)/[\w.'-]+\.lean", path) or item['stage'] not in FIELDS:
            raise ValueError(f'Invalid filing {path}')
        validate_parent(path, item)
        if any('|' in str(value) or '\n' in str(value) for value in item.values()):
            raise ValueError(f'Use single-line evidence without table delimiters in {path}')
        if item.get('competition') not in ('clear', 'unknown', 'rival', 'covered'):
            raise ValueError(f'Invalid competition state for {path}')
        if (item['stage'] == 'waiting' and not item['label'].endswith(f'({path})')
                and (not item.get('pr') or '(problems/' not in item['label'])):
            raise ValueError(f'Filing label does not match {path}')
        if item.get('next_utc'):
            dt.datetime.fromisoformat(item['next_utc'])
    return data


def reconcile(data, singles):
    """Attach verified single PRs only to the same receipt and path."""
    for path, number, receipt in re.findall(
            r'^- `([^`\n]+)` #(\d+), [^\n]*?UTC, receipt (\d+)\b', singles, re.MULTILINE):
        row = data.get(path)
        if row and row.get('receipt') == int(receipt) and not row.get('pr'):
            row['pr'] = int(number)


def pending_parents(data, *, include_external=True):
    """Group checked children by their exact pending prerequisite, oldest PR first."""
    children = {}
    for path, child in data.items():
        if child['stage'] != 'checked' or child['competition'] in ('covered', 'rival'):
            continue
        parent = data.get(child.get('prerequisite'))
        if parent and parent['stage'] == 'waiting' and parent.get('pr'):
            children.setdefault(parent['pr'], []).append(path)
        elif include_external and not parent and child.get('parent_pr'):
            children.setdefault(child['parent_pr'], []).append(path)
    return {number: sorted(children[number]) for number in sorted(children)}


def parent_queue(root, *, include_external=True):
    data = read(root)
    reconcile(data, (root / 'SINGLES.md').read_text())
    return pending_parents(data, include_external=include_external)


def render(path, item):
    notes = item['evidence']
    if item.get('next_utc'):
        notes += f" Next check at {item['next_utc']} UTC."
    if item['stage'] == 'checked':
        cells = [f'`{Path(path).stem}`', item['proof'], item['prerequisite'], notes]
    else:
        links = []
        if n := item.get('receipt'):
            links.append(f'[Site receipt {n}](https://lefttosolve.com/r/{n})')
        if n := item.get('pr'):
            links.append(f'[#{n}]({UPSTREAM}{n})')
        rivals = item['competition']
        if not item.get('pr') and item.get('platform') == 'site':
            # A confirmed live submission is already with the merger.
            rivals = 'site'
        elif not item.get('pr') and rivals == 'clear':
            if item.get('authorization') != 'granted':
                rivals = 'authorization'
            elif item.get('platform') != 'ready':
                rivals = 'platform'
        cells = [item['label'], ', '.join(links), item['head'], str(item['refreshes']), rivals, notes]
    return '| ' + ' | '.join(cells) + ' |'


def plan(file):
    text = file.read_text()
    if '<!-- filing-inventory -->' not in text:
        return text
    root = file.parent
    data = read(root)
    reconcile(data, (root / 'SINGLES.md').read_text())
    for stage, heading in FIELDS.items():
        lines = [render(p, r) for p, r in data.items() if r['stage'] == stage]
        marker = f'## {heading}\n'
        if text.count(marker) != 1:
            raise ValueError(f'Need exactly one {heading} section')
        text = text.replace(marker, marker + '\n'.join(lines) + '\n')
    return text + '\n' + (root / 'PARKED.md').read_text() + '\n' + (root / 'SKIPPED.md').read_text()


def track(data, args):
    path = args.path
    if not path or not re.fullmatch(r"(?:proofs|reductions)/[\w.'-]+\.lean", path):
        raise ValueError('track needs an exact path')
    if not args.evidence or '|' in args.evidence or '\n' in args.evidence:
        raise ValueError('supply the checker result and live evidence as a single line without pipes')
    raw = (ROOT / path).read_bytes()
    blob = hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest()
    if not args.blob or not re.fullmatch('[a-f0-9]{10,40}', args.blob) or not blob.startswith(args.blob):
        raise ValueError('checked Git blob does not match local bytes')
    old = data.get(path, {})
    if old.get('pr') or (old.get('receipt') and old['receipt'] != args.receipt):
        raise ValueError('reconcile the existing filing before changing its identity')
    if args.platform == 'site' and not args.receipt:
        raise ValueError('site delivery needs a verified live receipt')
    taken_at = None
    if args.receipt:
        recorded = (ROOT / '.oma/site-receipts.tsv').read_text().splitlines()
        for line in recorded:
            fields = line.split('\t', 4)
            if fields[2:] == [path, 'taken', f'receipt {args.receipt}']:
                taken_at = int(fields[0])
                break
        if taken_at is None:
            raise ValueError('receipt and path absent from local taken ledger')
        if not 0 < taken_at <= int(dt.datetime.now(dt.timezone.utc).timestamp()):
            raise ValueError('invalid time in local taken ledger')
    if args.next_utc:
        dt.datetime.strptime(args.next_utc, '%Y-%m-%d %H:%M').replace(tzinfo=dt.timezone.utc)
    row = {'stage': 'waiting' if args.receipt else 'checked', 'evidence': args.evidence,
           'head': f'`{blob}` (checked Git blob)', 'label': f'[{Path(path).stem}]({path})',
           'receipt': args.receipt, 'pr': None, 'refreshes': 0, 'next_utc': args.next_utc,
           'competition': args.competition, 'authorization': args.authorization, 'platform': args.platform,
           'proof': f'[Checked file]({path})', 'prerequisite': args.prerequisite}
    if not args.prerequisite or any('|' in x or '\n' in x for x in [args.prerequisite]):
        raise ValueError('invalid prerequisite')
    parent_pr = getattr(args, 'parent_pr', None)
    if parent_pr is None and old.get('prerequisite') == args.prerequisite:
        parent_pr = old.get('parent_pr')
    if parent_pr is not None:
        row['parent_pr'] = parent_pr
        validate_parent(path, row)
    data[path] = row
    return taken_at


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['list', 'sync', 'track'])
    parser.add_argument('path', nargs='?')
    parser.add_argument('--blob')
    parser.add_argument('--evidence')
    parser.add_argument('--receipt', type=int)
    parser.add_argument('--competition', choices=['clear', 'unknown', 'rival', 'covered'], default='unknown')
    parser.add_argument('--authorization', choices=['unconfirmed', 'granted'], default='unconfirmed')
    parser.add_argument('--platform', choices=['ready', 'review', 'uncertain', 'deferred', 'site'], default='review',
                        help='use site after verifying live delivery of this exact file and receipt')
    parser.add_argument('--next-utc')
    parser.add_argument('--parent-pr', type=int, help='external upstream PR containing the prerequisite')
    parser.add_argument('--prerequisite', default='See evidence')
    args = parser.parse_args()
    file = ROOT / FILE
    (ROOT / '.oma').mkdir(exist_ok=True)
    with (ROOT / '.oma/inventory.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        before = file.read_bytes()
        data = read(ROOT)
        reconcile(data, (ROOT / 'SINGLES.md').read_text())
        if args.action == 'track':
            try:
                taken_at = track(data, args)
            except (OSError, ValueError) as error:
                parser.error(str(error))
        if args.action != 'list':
            if file.read_bytes() != before:
                parser.error('ledger changed during sync, retry')
            temp = file.with_suffix('.json.tmp')
            temp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
            temp.replace(file)
        if args.action == 'track':
            pace.record_result('checked', args.path, args.evidence)
            if args.competition == 'clear' and args.platform == 'ready' and args.authorization == 'granted':
                pace.record_result('eligible', args.path, args.evidence)
            if args.platform == 'site':
                # The operator confirmed this specific live receipt. A local log alone is insufficient.
                pace.record_result('filed', args.path, f'Site receipt #{args.receipt}. {args.evidence}',
                                   filed_at=taken_at)
        for path, entry in data.items():
            if args.path and path != args.path:
                continue
            print(path, entry['stage'], 'PR', entry.get('pr'), entry.get('competition'),
                  entry.get('authorization'), entry.get('platform'), entry.get('next_utc'))


if __name__ == '__main__':
    main()
