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


PROOF_STAGES = {'fast', 'ordinary', 'exceptional'}


def exclusions(events, now):
    """Only final or explicitly deferred decisions keep a lead out of discovery."""
    blocked = set()
    for event in events:
        target = event.get('target')
        if event['op'] == 'stop' and target:
            state = event.get('state')
            if state in ('dropped', 'parked', 'completed') or event.get('until', 0) > now:
                blocked.add(target)
            else:
                blocked.discard(target)
        if event['op'] == 'result' and event['kind'] in ('checked', 'filed'):
            blocked.add(target)
    job = current(events, now)
    if job:
        blocked.add(job['target'])
    return blocked


def current(events, now):
    spent, answers, budgets = {}, {}, {}
    extensions = collections.Counter()
    job = None
    for event in events:
        op = event['op']
        if op == 'start':
            stage = event['stage']
            key = (event['target'], 'proof' if stage in PROOF_STAGES else stage)
            if event.get('new_idea'):
                spent.pop(key, None)
                answers.pop(key, None)
                budgets.pop(key, None)
                extensions.pop(key, None)
            original = budgets.setdefault(key, stage)
            job = dict(event, stage=original, elapsed=spent.get(key, 0), running=event['at'],
                       answer=answers.get(key, ''), extra=extensions[key])
        elif op in ('stop', 'pause'):
            if job['running'] is not None:
                job['elapsed'] += event['at'] - job['running']
            job['running'] = None
            spent[key] = job['elapsed']
            if op == 'stop':
                job = None
        elif op == 'resume':
            job['running'] = event['at']
        elif op == 'half':
            answers[key] = job['answer'] = event['note']
        elif op == 'extend':
            extensions[key] += event['minutes']
            job['extra'] = extensions[key]
    if job and job['running'] is not None:
        job['elapsed'] += now - job['running']
    return job


def warning(job):
    limit = LIMITS.get(job['stage'])
    if not limit:
        return ''
    total = limit + job.get('extra', 0)
    if job['elapsed'] >= total * 60:
        return f"TIME BOX OVER for {job['target']} ({total} active minutes). Stop and record the obstacle or result."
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
    if op == 'extend':
        if job['stage'] not in PROOF_STAGES or warning(job).startswith('TIME BOX OVER'):
            raise ValueError('extend only an unexpired proof budget')
        if event['minutes'] <= 0 or not event['note'].strip() or not event['evidence'].strip():
            raise ValueError('give positive minutes, the finite obligation and evidence that it fits')
    if op == 'resume' and job['running'] is not None:
        raise ValueError('already running')
    if op == 'pause' and job['running'] is None:
        raise ValueError('already paused')
    if op == 'half' and job['stage'] not in ('fast', 'ordinary', 'exceptional'):
        raise ValueError('only proof work needs a halfway answer')
    if op == 'half' and not event['note'].strip():
        raise ValueError('give the remaining obligation and route, or stop')


def with_singles(events, text, verified=None):
    """Include the sender's verified PR records without writing a second ledger."""
    records = list(events)
    for path, number, stamp in re.findall(
            r"^- `((?:proofs|reductions)/[\w.'-]+\.lean)` #(\d+), (\d{4}-\d\d-\d\d \d\d:\d\d) UTC", text, re.MULTILINE):
        item = (verified or {}).get(number, {})
        when = dt.datetime.fromisoformat(item.get('createdAt', stamp)).replace(tzinfo=dt.timezone.utc)
        if item.get('mergedAt'):
            records.append({'op': 'result', 'kind': 'merged-' + category(path),
                            'at': int(dt.datetime.fromisoformat(item['mergedAt']).timestamp()),
                            'target': path, 'note': '#' + number})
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
            # A site filing may be confirmed later. Keep the clock on journal time.
            occurred = e.get('filed_at', at) if e['kind'] == 'filed' else at
            if occurred >= start:
                outcomes[e['kind']].add(key)
            if e['kind'] == 'eligible':
                eligible.setdefault(key, at)
            elif e['kind'] == 'filed':
                filed[key] = min(occurred, filed.get(key, occurred))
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


def active_start(events, now, budget=86400):
    remaining = budget
    end = now
    for event in reversed(events):
        if event['op'] in ('stop', 'pause'):
            end = event['at']
        elif event['op'] in ('start', 'resume'):
            if end - event['at'] >= remaining:
                return end - remaining
            remaining -= end - event['at']
    return next((e['at'] for e in events if e['op'] == 'start'), now)


def report(events, now, hours, active_day=False):
    start = active_start(events, now) if active_day else now - hours * 3600
    cache = ROOT / '.oma/pr-times.json'
    verified = json.loads(cache.read_text()) if cache.exists() else {}
    tracked = with_singles(events, (ROOT / 'SINGLES.md').read_text(), verified)
    print('GitHub timestamps cached for', len(verified), 'PRs. Other singles use ledger times.')
    seconds, outcomes, eligible, filed = totals(tracked, start, now)
    total = sum(seconds.values())
    taken = receipts(ROOT / '.oma/site-receipts.tsv', start)
    print('Last active day' if active_day else f'Last {hours} wall hours',
          f'{total / 3600:.2f} recorded active hours')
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
    if active_day and total >= 86400:
        if seconds['maintenance'] > 0.15 * total:
            print('Group routine checks and return the excess maintenance time to root discovery.')
        if cohort - filed.keys():
            print('Reconcile eligible paths missing verified filings before expanding discovery.')
        if roots < 9:
            print('Below three roots per eight hours. Review competition losses and screened lead supply.')
        else:
            print('Root pace meets the initial floor. Review losses and avoidable rejections before tuning.')
    job = current(events, now)
    if job:
        if job['extra']:
            print('Extended proof budget:', LIMITS[job['stage']] + job['extra'], 'active minutes')
        print(job['target'], job['stage'], 'paused' if job['running'] is None else 'running',
              f"{job['elapsed']/60:.1f} min", warning(job))


def review_due(events, now):
    last = max((e['at'] for e in events if e['op'] == 'review'), default=0)
    return sum(totals(events, last, now)[0].values()) >= 24 * 3600


def record(args, events, now):
    event = dict(vars(args), at=now)
    job = current(events, now)
    if args.op == 'review':
        if not review_due(events, now) or not args.note.strip():
            raise ValueError('review needs 24 recorded active hours and a decision')
        return [event]
    validate(event, job)
    if args.op == 'start':
        previous = next((e for e in reversed(events) if e['op'] == 'stop' and e.get('target') == args.target), {})
        if args.new_idea and previous.get('state') != 'parked':
            raise ValueError('only a parked problem can be reopened with a new idea')
        if previous.get('state') == 'parked' and not args.new_idea:
            raise ValueError('a parked problem needs --new-idea')
        if args.new_idea and not args.new_idea.strip():
            raise ValueError('document a new mathematical idea')
        candidate = current([*events, event], now)
        if warning(candidate).startswith('TIME BOX OVER'):
            raise ValueError('cumulative budget exhausted. Park or document a new idea')
    if args.op == 'half':
        if args.decision == 'no':
            return [{'at': now, 'op': 'stop', 'state': 'parked', 'note': args.note, 'target': job['target']}]
        if not args.route or not args.route.strip():
            raise ValueError('yes requires both the remaining obligation and a concrete route')
    if args.op == 'extend':
        event['target'] = job['target']
    if args.op == 'stop':
        if not args.note.strip():
            raise ValueError('record an obstacle or result')
        event['target'] = job['target']
        if args.state == 'deferred':
            if not args.minutes or args.minutes <= 0:
                raise ValueError('deferred work needs a positive --minutes retry')
            event['until'] = now + 60 * args.minutes
    if args.op == 'result' and job and args.target == job['target'] and args.kind in ('checked', 'filed'):
        return [event, {'op': 'stop', 'at': now, 'state': 'completed', 'target': args.target, 'note': args.note}]
    return [event]


def record_result(kind, target, note, *, filed_at=None):
    with JOURNAL.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        events = read(JOURNAL)
        if any(e.get('kind') == kind and e.get('target') == target for e in events):
            return
        args = argparse.Namespace(op='result', kind=kind, target=target, note=note)
        now = int(time.time())
        records = record(args, events, now)
        if filed_at is not None:
            if kind != 'filed' or type(filed_at) is not int or not 0 < filed_at <= now:
                raise ValueError('invalid filing time')
            records[0]['filed_at'] = filed_at
        with JOURNAL.open('a') as stream:
            for event in records:
                print(json.dumps(event), file=stream)


def pick(cache, events, now, lane):
    """Start feasibility review only. Never promote a lead or take a lease."""
    if not 0 <= now - cache.get('observed', 0) <= 900:
        raise ValueError('refresh stale shortlist with pipeline.py --live')
    blocked = exclusions(events, now)
    tried = {e['target'] for e in events if e['op'] == 'start' and e['at'] >= cache['observed']}
    for row in cache['leads']:
        if (row['lane'] == lane and row['screen'] == 'screen'
                and row['path'] not in blocked and row['path'] not in tried):
            return argparse.Namespace(op='start', stage='triage', lane=lane, target=row['path'],
                                      note='preliminary filters at ' + cache['commit'], new_idea=None)
    raise ValueError('no unused screened lead in this lane. Refresh discovery or change offset')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest='op', required=True)
    cmds.add_parser('pick').add_argument('lane', choices=['root', 'closure'])
    start = cmds.add_parser('start')
    start.add_argument('stage', choices=[*LIMITS, 'maintenance'])
    start.add_argument('lane', choices=LANES)
    start.add_argument('target')
    start.add_argument('note', nargs='?', default='')
    start.add_argument('--new-idea', help='written reason for reopening a parked proof')
    for op in ('pause', 'resume'):
        cmds.add_parser(op)
    half = cmds.add_parser('half')
    half.add_argument('decision', choices=['yes', 'no'])
    half.add_argument('note', help='remaining obligation')
    half.add_argument('route', nargs='?')
    extend = cmds.add_parser('extend', help='record a bounded extension for a proof nearing completion')
    extend.add_argument('minutes', type=int, help='additional active minutes')
    extend.add_argument('note', help='finite remaining obligation')
    extend.add_argument('evidence', help='why the remaining work fits')
    stop = cmds.add_parser('stop')
    stop.add_argument('note')
    stop.add_argument('--state', choices=['interrupted', 'parked', 'dropped', 'completed', 'deferred'],
                      default='interrupted')
    stop.add_argument('--minutes', type=int)
    cmds.add_parser('review').add_argument('note')
    result = cmds.add_parser('result')
    result.add_argument('kind', choices=RESULTS)
    result.add_argument('target')
    result.add_argument('note')
    summary = cmds.add_parser('report')
    summary.add_argument('--hours', type=int, default=72)
    summary.add_argument('--active-day', action='store_true')
    args = parser.parse_args()
    JOURNAL.parent.mkdir(exist_ok=True)
    with JOURNAL.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        events = read(JOURNAL)
        now = int(time.time())
        if args.op == 'report':
            if args.hours <= 0:
                parser.error('hours must be positive')
            report(events, now, args.hours, args.active_day)
            return
        try:
            if args.op == 'pick':
                cache = ROOT / '.oma/pipeline.json'
                if not cache.is_file():
                    parser.error('run pipeline.py --live first')
                args = pick(json.loads(cache.read_text()), events, now, args.lane)
            records = record(args, events, now)
        except ValueError as exc:
            parser.error(str(exc))
        with JOURNAL.open('a') as stream:
            for event in records:
                print(json.dumps(event), file=stream)
        print(dt.datetime.fromtimestamp(now, dt.timezone.utc).isoformat(), args.op, getattr(args, 'target', ''))
        if review_due(events + records, now):
            print('REVIEW DUE: evaluate the last 24 active hours before changing allocations')


if __name__ == '__main__':
    main()
