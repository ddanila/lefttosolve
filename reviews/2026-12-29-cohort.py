"""Reproduce the 55-commit comparison. All inputs are local, including optional Git data."""

import argparse
import csv
import datetime as dt
import hashlib
import json
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
AT = '2026-12-29T20:41:20Z'
START, END = '2026-12-25', '2026-12-29'
CUTOFF = dt.datetime.fromisoformat(AT)
WAIT = dt.timedelta(hours=48)
STEP = re.compile(r'proofs/(.+\.R[0-9]+)\.H[0-9]+\.lean')
OID = re.compile(r'[0-9a-f]{40}')
TABLE = '7b0bf68a6cc53b9b39213a1998d323b7ad51494092be0aa04fa24307ee1459bb'
SOLVED = '0c28c1b402d444ade506dfa7c11cc50705a56b83968d15e3c7dd0baa78bbf67c'
HEAD = 'bb38f5f4340173a844484ca472269a58aebc67bc4482e22e249bda5641812ab4'
LAST = 172710


def check(ok, where):
    if not ok:
        raise ValueError(f'cohort mismatch at {where}')


def table(name):
    with (HERE / f'2026-12-29-{name}.tsv').open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def elapsed(row):
    return CUTOFF - dt.datetime.fromisoformat(row['reduction_added']) - WAIT


def period(row):
    added = dt.datetime.fromisoformat(row['reduction_added'])
    landed = dt.datetime.fromisoformat(row['landed_at'])
    check(added <= landed <= CUTOFF, row['receipt'])
    if landed > added + WAIT:
        return 'older'
    return 'elapsed' if elapsed(row) >= dt.timedelta(0) else 'waiting'


def record(row):
    ref = row['record']
    if ref == '-':
        return 'absent'
    if ref == 'r/' + row['receipt']:
        return 'exact'
    check(re.fullmatch('pull/[1-9][0-9]*', ref), ref)
    return 'other'


def group(rows, author, bucket):
    return [r for r in rows if r['author'] == author and period(r) == bucket]


def summarize(rows, own):
    check(len(rows) == len({r['receipt'] for r in rows}) == 541, 'samples')
    check([int(r['receipt']) for r in rows] == sorted(int(r['receipt']) for r in rows), 'order')
    commits = {v['landing'] for v in own.values()}
    check(len(own) == 117 and len(commits) == 55, 'signed step receipts')
    check({r['landing'] for r in rows} <= commits, 'commit scope')
    mine = {r['receipt'] for r in rows if r['author'] == 'ddanila'}
    check(set(own) - mine == {'164500'} and mine <= set(own), 'only replacement')
    waiting = {r['receipt']: r for r in table('steps')}
    check(set(waiting) == {r['receipt'] for r in rows
                           if r['receipt'] in mine and record(r) == 'absent'}, '109 steps')
    sources = {}
    for r in rows:
        n = r['receipt']
        check(r['author'] in ('ddanila', 'other'), n)
        check(OID.fullmatch(r['landing']) and OID.fullmatch(r['reduction_commit']), n)
        check(re.fullmatch(r'(?:pull|r)/[1-9][0-9]*', r['reduction_source']), n)
        for key, stamp in [('landing', 'landed_at'), ('reduction_commit', 'reduction_added')]:
            check(sources.setdefault(r[key], r[stamp]) == r[stamp], n)
        if n in mine:
            v = own[n]
            check((r['landing'], r['landed_at']) == (v['landing'], v['landed_at']), n)
            check(r['record'] == (v['source'] if v['record'] != 'unlisted' else '-'), n)
        if n in waiting:
            v = waiting[n]
            check([r['reduction_' + f] for f in ('source', 'commit', 'added')] ==
                  [v['parent_' + f] for f in ('source', 'commit', 'added')], n)
    check(len({r['reduction_commit'] for r in rows}) == 274 and len(sources) == 312, 'pins')
    expected = {
        ('ddanila', 'older'): (6, 0, 0), ('other', 'older'): (19, 0, 32),
        ('ddanila', 'elapsed'): (0, 1, 84), ('other', 'elapsed'): (1, 1, 307),
        ('ddanila', 'waiting'): (0, 0, 25), ('other', 'waiting'): (0, 0, 65),
    }
    for (author, age), values in expected.items():
        counts = Counter(record(r) for r in group(rows, author, age))
        check(tuple(counts[x] for x in ('exact', 'other', 'absent')) == values, (author, age))
        print(author, age, dict(counts))
    ours, theirs = [group(rows, who, 'elapsed') for who in ('ddanila', 'other')]
    both = {r['landing'] for r in ours} & {r['landing'] for r in theirs}
    check(len(both) == 36, 'shared commits')
    for sample, shared, delayed in ((ours, (70, 70), (34, 34)), (theirs, (281, 279), (108, 107))):
        for subset, result in (([v for v in sample if v['landing'] in both], shared),
                               ([v for v in sample if elapsed(v) >= WAIT], delayed)):
            check((len(subset), sum(record(v) == 'absent' for v in subset)) == result, result)
    siblings = [v for v in rows if v['receipt'] in ('152732', '152910')]
    check(len(siblings) == 2 and all(r['reduction_source'] == 'pull/380499'
          and r['record'] == '-' and r['reduction_added'] == '2026-12-27T00:36:24Z'
          for r in siblings), 'shared reduction')
    return commits


def read_log(folder, needed):
    """Match the public receipt chain. The final page may now contain later arrivals."""
    previous = '0' * 64
    found = {}
    for start in range(0, LAST, 1000):
        batch = json.loads((folder / f'log{start}').read_bytes())['receipts']
        count = min(1000, LAST - start)
        check(len(batch) >= count, start)
        for idx, row in enumerate(batch[:count], start + 1):
            line = row['line']
            tag, n, _, who, path, oid, _, _, _, prev = line.split(' ')
            check((tag, n, row['seq'], prev) == ('r1', str(idx), idx, previous), idx)
            previous = hashlib.sha256(line.encode()).hexdigest()
            check(previous == row['entryHash'], n)
            if n in needed:
                found[n] = (who, path, oid, previous)
    check(found.keys() == needed and previous == HEAD, 'public head')
    return found

class History:
    """Read the pinned trees without checking out a branch or fetching missing blobs."""

    def __init__(self, path):
        self.command = ['git', '--no-replace-objects', '--no-lazy-fetch', '-C', str(path)]
        self.parents = {}
        self.messages = {}

    def git(self, *args):
        return subprocess.check_output([*self.command, *args], text=True)

    def visit(self, oid, timestamp):
        if oid in self.parents:
            return self.parents[oid]
        raw = self.git('cat-file', 'commit', oid)
        header, _, message = raw.partition('\n\n')
        line = next(s for s in header.splitlines() if s.startswith('committer '))
        check(int(line.split()[-2]) == dt.datetime.fromisoformat(timestamp).timestamp(), oid)
        parent = next(s.split()[1] for s in header.splitlines() if s.startswith('parent '))
        self.parents[oid] = parent
        self.messages[oid] = message
        return parent

    def files(self, oid, paths):
        lines = self.git('ls-tree', '-r', oid, '--', *sorted(paths)).splitlines()
        result = {}
        for line in lines:
            meta, path = line.split('\t')
            mode, kind, value = meta.split()
            check(path in paths and mode == '100644' and kind == 'blob', path)
            result[path] = value
        return result

    def landing(self, oid, timestamp):
        base = self.visit(oid, timestamp)
        message = self.messages[oid].splitlines()
        count = re.match(r'^\[site\] (\d+) files?\b', message[0])
        receipts = {}
        for line in message:
            if line.startswith('Receipt: '):
                _, n, path, who, digest = line.split()
                check(path not in receipts and re.fullmatch('[1-9][0-9]*', n), n)
                receipts[path] = n, who, digest
        check(count and int(count[1]) == len(receipts), oid)
        lines = self.git('diff-tree', '-r', '--no-renames', '--no-commit-id', '--raw',
                         '--no-abbrev', base, oid).splitlines()
        for line in lines:
            meta, path = line.split('\t')
            _, mode, old, blob, how = meta.split()
            check(how in ('A', 'M') and (how == 'A') == (old == '0' * 40), path)
            check(mode == '100644', path)
            n, who, digest = receipts.pop(path)
            yield n, who, path, blob, digest, how
        check(not receipts, oid)


def replay(rows, own, history, receipts, solved):
    """Derive the sample from every landed file and look up its reduction on both sides."""
    steps = {}
    kinds = Counter()
    tagged = {}
    seen = set()
    authors = set()
    commits = {v['landing']: v['landed_at'] for v in own.values()}
    for c, at in commits.items():
        for n, who, path, blob, digest, how in history.landing(c, at):
            check(n not in seen, n)
            seen.add(n)
            authors.add(who.lower())
            tagged[n] = (who, path, blob, digest)
            step = STEP.fullmatch(path)
            if path.startswith('proofs/'):
                kinds['step' if step else 'root', how] += 1
            else:
                kinds[path.split('/')[0], how] += 1
            if step and who.lower() == 'ddanila':
                r = own[n]
                check((path, blob, c, digest) == (r['path'], r['blob'], r['landing'], r['entry_hash']), n)
                check((how == 'M') == (n == '164500'), n)
            if step and how == 'A':
                steps[n] = (who, path, c, 'reductions/' + step[1] + '.lean')
    check(kinds == {('statements', 'A'): 146, ('reductions', 'A'): 463, ('step', 'A'): 541,
                    ('step', 'M'): 48, ('root', 'A'): 62, ('root', 'M'): 179}, 'types')
    check(len(authors) == 58 and len(seen) == 1439, 'files and authors')
    check(steps.keys() == {r['receipt'] for r in rows}, 'all new steps')
    needed = set(seen) | {r['reduction_source'][2:] for r in rows if r['reduction_source'].startswith('r/')}
    log = read_log(receipts, needed)
    check(all(log[n] == values for n, values in tagged.items()), 'landing tags')
    data = solved.read_bytes()
    check(hashlib.sha256(data).hexdigest() == SOLVED, 'public solution snapshot')
    listings = json.loads(data)['solved']
    targets = {v['problem_id']: v for v in listings}
    check(len(listings) == len(targets) == 106955, 'public list length')
    wanted = defaultdict(set)
    sources = {}
    peers = set()
    for r in rows:
        n = r['receipt']
        who, path, landing, reduction = steps[n]
        check((who.lower() == 'ddanila') == (r['author'] == 'ddanila'), n)
        check(landing == r['landing'], n)
        if r['author'] == 'other' and period(r) == 'elapsed' and record(r) == 'absent':
            peers.add(who.lower())
        sol = targets.get(path[7:-5])
        if record(r) == 'absent':
            check(sol is None, n)
        elif record(r) == 'exact':
            check(sol and sol['pr_url'] == f'https://lefttosolve.com/r/{n}#{path}'
                  and sol['handle'].lower() == who.lower(), n)
        else:
            check(sol and sol['pr_url'] == 'https://github.com/lefttosolve2/open-math-agents/' + r['record'], n)
        c, ref = r['reduction_commit'], r['reduction_source']
        check(sources.setdefault(reduction, (c, ref)) == (c, ref), n)
        parent = history.visit(c, r['reduction_added'])
        for oid in (landing, c, parent):
            wanted[oid].add(reduction)
    check(len(peers) == 24 and len(sources) == 428, 'peer and parent counts')
    check(sum(v[1].startswith('r/') for v in sources.values()) == 296, 'site parents')
    trees = {oid: history.files(oid, paths) for oid, paths in wanted.items()}
    for path, (c, ref) in sources.items():
        blob = trees[c][path]
        check(path not in trees[history.parents[c]], path)
        if ref.startswith('r/'):
            seq = ref[2:]
            who, target, original, digest = log[seq]
            check((path, blob) == (target, original), seq)
            tag = f'Receipt: {seq} {path} {who} {digest}'
            check(tag in history.messages[c].splitlines(), seq)
        else:
            check(re.search(r'#' + ref[5:] + r'\b', history.messages[c]), ref)
    for n, (_, _, landing, path) in steps.items():
        check(trees[landing][path] == trees[sources[path][0]][path], n)
    print('Verified 1,439 landed files, 428 reductions and 541 new step proofs')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, help='local upstream Git repository')
    parser.add_argument('--receipts', type=Path, help='folder with the public receipt pages')
    parser.add_argument('--solved', type=Path, help='saved JSON response at the audit time')
    args = parser.parse_args()
    flags = (args.upstream, args.receipts, args.solved)
    if any(flags) and not all(flags):
        parser.error('full replay requires --upstream, --receipts and --solved')
    own = {v['receipt']: v for v in table('receipts') if v['state'] == 'landed'
           and START <= v['landed_at'][:10] < END and STEP.fullmatch(v['path'])}
    rows = table('cohort')
    summarize(rows, own)
    check(hashlib.sha256(Path(__file__).with_suffix('.tsv').read_bytes()).hexdigest() == TABLE, 'table')
    if all(flags):
        replay(rows, own, History(args.upstream), args.receipts, args.solved)


if __name__ == '__main__':
    main()
