"""Cross-check December 31 queue totals, workflow intervals and posted points offline."""
import csv
from collections import Counter
from datetime import datetime, timedelta
from pathlib import Path

HERE = Path(__file__).parent
STATES = ('ok', 'held', 'owed', 'refused', 'withheld')
stamp = datetime.fromisoformat


def read(name):
    with (HERE / f'2026-12-{name}.tsv').open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def require(test, details):
    if not test:
        raise ValueError(details)


def sweeps():
    rows = read('31-sweeps')
    ids = set()
    jobs = {}
    seen = Counter()
    passes = Counter()
    total = Counter()
    previous = stamp('2026-12-29T14:33:00Z')
    good = []
    for row in rows:
        run, job = row['run'], row['job']
        key = (job, row['started'])
        require(key not in ids, key)
        ids.add(key)
        require(jobs.setdefault(run, job) == job, run)
        if row['conclusion'] == 'failure':
            require(job == '162500544311' and row['started'] == row['finished'] == '-', job)
        else:
            require(row['conclusion'] == 'success', job)
            start, end = stamp(row['started']), stamp(row['finished'])
            require(previous < start < end <= stamp('2026-12-31T10:07:00Z'), key)
            previous = end
            seen[job] += 1
        counts = [row[k] for k in STATES]
        if '-' in counts:
            require(counts == ['-'] * len(STATES), key)
            continue
        require(row['conclusion'] == 'success' and all(v.isdigit() for v in counts), key)
        require(sum(map(int, counts)) == 200, key)
        total.update({k: int(row[k]) for k in STATES})
        passes[job] += 1
        good.append((start, end))
    require(len(jobs) == len(set(jobs.values())) == 10 and len(rows) == 46, jobs)
    require(sum(seen.values()) == 45 and len(good) == 42, passes)
    require(seen - passes == {'162859519879': 1, '163274704908': 1, '163807383574': 1}, seen)
    require([total[k] for k in STATES] == [5229, 1879, 1184, 108, 0], total)
    require(max(end - start for start, end in good) == timedelta(seconds=7113), good)
    print(f'{len(jobs)} jobs, {len(good)} passes, {sum(total.values())} attempts', dict(total))
    return good


def queue():
    rows = read('31-queue')
    require(len(rows) == 23, len(rows))
    dates = [stamp(r['observed']) for r in rows]
    require(dates == sorted(set(dates)), dates)
    for r in rows:
        require(sum(int(r['credit_' + k]) for k in STATES) == int(r['landed']), r)
    for k, expected in [('landed', 11169), ('credit_ok', 8575), ('credit_owed', 1322),
                        ('credit_held', 985), ('credit_refused', 287), ('credit_withheld', 0)]:
        require(int(rows[-1][k]) - int(rows[0][k]) == expected, k)
    print('Queue snapshots', dates[0], dates[-1])


def awards(good):
    cohort = {r['receipt']: r for r in read('29-cohort') if r['author'] == 'ddanila'}
    receipts = {r['receipt']: r for r in read('29-receipts')}
    profile = read('31-profile')
    require(len({x['entry'] for x in profile}) == len(profile), 'duplicate profile entry')
    by_id = {p['entry'][2:]: p for p in profile if p['entry'].startswith('r/')}
    paid = 0
    selected = []
    for n, p in by_id.items():
        t = stamp(p['profile_utc'])
        if p['view'] != 'awarded' or not stamp('2026-12-30T00:00:00Z') <= t < stamp('2026-12-31T05:24:32Z'):
            continue
        require(p['public_source'] == p['entry'], n)
        r = receipts[n]
        c = cohort[n]
        require(r['state'] == 'landed' and r['path'] == f"proofs/{p['target']}.lean", n)
        require(r['landing'] == c['landing'] and r['landed_at'] == c['landed_at'], n)
        landed = stamp(c['landed_at'])
        threshold = stamp(c['reduction_added']) + timedelta(hours=48)
        require(landed < threshold < t, n)
        require(timedelta(hours=84) < t - threshold < timedelta(hours=90), n)
        if n in {'135740', '135773'}:
            require((t - threshold) // timedelta(minutes=1) == 88 * 60 + 20, n)
        if n == '150255':
            require((t - threshold) // timedelta(minutes=1) == 89 * 60 + 43, n)
            require((t - landed) // timedelta(minutes=1) == 104 * 60 + 48, n)
        intervals = [(start, end) for start, end in good if start <= t <= end]
        require(len(intervals) == 1, n)
        start, end = intervals[0]
        seconds = int((end - t).total_seconds())
        paid += int(p['awarded'])
        selected.append((n, start, end, seconds))
        print(n, p['awarded'], 'points, since landing', t - landed,
              'since reduction reached 48 h', t - threshold, 'until log', end - t)
    require(len(selected) == 8 and paid == 36 and len({s[1] for s in selected}) == 6, selected)
    require(sorted(s[-1] for s in selected) == [10, 11, 14, 15, 18, 18, 23, 29], selected)
    for n, seconds in [('151343', 125), ('154302', 59)]:
        p = by_id[n]
        c = cohort[n]
        require(p['public_source'] == p['entry'], n)
        landed = stamp(c['landed_at'])
        require(stamp(c['reduction_added']) + timedelta(hours=48) < landed, n)
        require(p['view'] == 'awarded' and int(p['awarded']) == 1, n)
        require(int((stamp(p['profile_utc']) - landed).total_seconds()) == seconds, n)


if __name__ == '__main__':
    queue()
    awards(sweeps())
