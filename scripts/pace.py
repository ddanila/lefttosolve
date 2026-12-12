"""Local active-time journal and outcome report for one proving agent."""
import argparse
import collections
import datetime as dt
import fcntl
import json
import re
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
JOURNAL = ROOT / '.oma/pace.jsonl'
LIMITS = {'triage': 5, 'screen': 15, 'fast': 30, 'ordinary': 60, 'exceptional': 180}
LANES = {'root': 60, 'closure': 20, 'research': 10, 'maintenance': 10}
RESULTS = ('checked', 'eligible', 'filed', 'merged-root', 'merged-leaf', 'merged-reduction',
           'tree-closed', 'lost-ahead', 'lost-behind', 'lost-unknown', 'lint-failed', 'checker-failed')


def read(path):
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines()]


def current(events, now):
    job = None
    for event in events:
        op = event['op']
        if op == 'start':
            job = dict(event, elapsed=0, running=event['at'], answer='')
        elif op == 'stop':
            job = None
        elif op == 'pause':
            job['elapsed'] += event['at'] - job['running']
            job['running'] = None
        elif op == 'resume':
            job['running'] = event['at']
        elif op == 'half':
            job['answer'] = event['note']
    if job and job['running'] is not None:
        job['elapsed'] += now - job['running']
    return job


def warning(job):
    limit = LIMITS.get(job['stage'])
    if not limit:
        return ''
    if job['elapsed'] >= limit * 60:
        return f"TIME BOX OVER for {job['target']} ({limit} active minutes). Stop and record the obstacle or result."
    if job['stage'] in ('fast', 'ordinary', 'exceptional') and job['elapsed'] >= limit * 30 and not job['answer']:
        return f"HALF-TIME ANSWER due for {job['target']}. Record the exact obligation and route or stop."
    return ''


def validate(event, job):
    op = event['op']
    if (op in ('result', 'start') and event.get('lane') != 'maintenance'
            and not re.fullmatch(r"(?:proofs|reductions)/[\w.'-]+\.lean", event['target'])):
        raise ValueError('use the exact intended proof or reduction path')
    if op == 'result':
        if not event['note'].strip():
            raise ValueError('include evidence for the outcome')
        return
    if op == 'start':
        if job:
            raise ValueError('stop the current timer first')
        if (event['stage'] == 'maintenance') != (event['lane'] == 'maintenance'):
            raise ValueError('use maintenance for both stage and lane')
        if event['stage'] == 'exceptional' and not event['note'].strip():
            raise ValueError('an exceptional box needs a written reason')
        return
    if not job:
        raise ValueError('no active job')
    if op == 'resume' and job['running'] is not None:
        raise ValueError('already running')
    if op == 'pause' and job['running'] is None:
        raise ValueError('already paused')
    if op == 'half' and job['stage'] not in ('fast', 'ordinary', 'exceptional'):
        raise ValueError('only proof work needs a halfway answer')
    if op == 'half' and not event['note'].strip():
        raise ValueError('give the remaining obligation and route, or stop')


def with_singles(events, text):
    """Include the sender's verified PR records without writing a second ledger."""
    records = list(events)
    for path, number, stamp in re.findall(
            r"^- `((?:proofs|reductions)/[\w.'-]+\.lean)` #(\d+), (\d{4}-\d\d-\d\d \d\d:\d\d) UTC", text, re.MULTILINE):
        when = dt.datetime.fromisoformat(stamp).replace(tzinfo=dt.timezone.utc)
        records.append({'op': 'result', 'kind': 'filed', 'at': int(when.timestamp()),
                        'target': path, 'note': '#' + number})
    return sorted(records, key=lambda e: e['at'])


def totals(events, start, now):
    seconds = collections.Counter()
    outcomes = collections.defaultdict(set)
    eligible, filed = {}, {}
    lane = running = None
    for e in [*events, {'op': 'stop', 'at': now}]:
        at = e['at']
        if running is not None:
            seconds[lane] += max(0, at - max(start, running))
            running = at
        if e['op'] == 'start':
            lane, running = e['lane'], at
        elif e['op'] == 'resume':
            running = at
        elif e['op'] in ('pause', 'stop'):
            running = None
        elif e['op'] == 'result':
            key = e['target']
            if at >= start:
                outcomes[e['kind']].add(key)
            if e['kind'] == 'eligible':
                eligible.setdefault(key, at)
            elif e['kind'] == 'filed':
                filed.setdefault(key, at)
    return seconds, outcomes, eligible, filed


def receipts(path, start):
    rows = {}
    if path.exists():
        for line in path.read_text().splitlines():
            stamp, _, target, state, receipt = line.split('\t', 4)
            if state == 'taken' and int(stamp) >= start:
                rows.setdefault(target, (int(stamp), receipt))
    return rows


def category(path):
    if path.startswith('reductions/'):
        return 'reduction'
    return 'leaf' if re.search(r'\.R\d+\.H\d+\.lean$', path) else 'root'


def report(events, now, hours):
    start = now - hours * 3600
    tracked = with_singles(events, (ROOT / 'SINGLES.md').read_text())
    seconds, outcomes, eligible, filed = totals(tracked, start, now)
    total = sum(seconds.values())
    taken = receipts(ROOT / '.oma/site-receipts.tsv', start)
    print(f'Last {hours} wall hours, {total / 3600:.2f} recorded active hours')
    print('Unique paths with site receipts:', dict(collections.Counter(map(category, taken))))
    for lane, goal in LANES.items():
        print(f'{lane}: {seconds[lane]/60:.1f} min ({100*seconds[lane]/max(1,total):.1f}%, target {goal}%)')
    print('Recorded outcomes:', {k: len(v) for k, v in outcomes.items()})
    cohort = outcomes['eligible']
    print(f'Eligible paths with verified filing: {len(cohort & filed.keys())}/{len(cohort)}')
    losses = {e['target'] for e in events if e['op'] == 'result' and e['kind'].startswith('lost-')}
    for key, stamp in eligible.items():
        if key in losses and key not in filed:
            continue
        if filed.get(key, now) - stamp > 900 and (key not in filed or stamp >= start):
            print('LATE' if key in filed else 'OVERDUE', key)
    if total:
        first = max(start, next(e['at'] for e in events if e['op'] == 'start') // 60 * 60)
        roots = sum(category(p) == 'root' for p, stamp in filed.items()
                    if stamp >= first and p.startswith('proofs/'))
        print(f'Verified root filings per 8 recorded active hours: {roots * 28800 / total:.2f}')
    job = current(events, now)
    if job:
        print(job['target'], job['stage'], 'paused' if job['running'] is None else 'running',
              f"{job['elapsed']/60:.1f} min", warning(job))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest='op', required=True)
    start = cmds.add_parser('start')
    start.add_argument('stage', choices=[*LIMITS, 'maintenance'])
    start.add_argument('lane', choices=LANES)
    start.add_argument('target')
    start.add_argument('note', nargs='?', default='')
    for op in ('pause', 'resume'):
        cmds.add_parser(op)
    for op in ('half', 'stop'):
        cmds.add_parser(op).add_argument('note')
    result = cmds.add_parser('result')
    result.add_argument('kind', choices=RESULTS)
    result.add_argument('target')
    result.add_argument('note')
    cmds.add_parser('report').add_argument('--hours', type=int, default=72)
    args = parser.parse_args()
    JOURNAL.parent.mkdir(exist_ok=True)
    with JOURNAL.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        events = read(JOURNAL)
        now = int(time.time())
        if args.op == 'report':
            if args.hours <= 0:
                parser.error('hours must be positive')
            report(events, now, args.hours)
            return
        event = dict(vars(args), at=now)
        try:
            validate(event, current(events, now))
        except ValueError as exc:
            parser.error(str(exc))
        with JOURNAL.open('a') as stream:
            print(json.dumps(event), file=stream)
        print(dt.datetime.fromtimestamp(now, dt.timezone.utc).isoformat(), args.op)


if __name__ == '__main__':
    main()
