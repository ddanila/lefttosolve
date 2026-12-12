"""Rank proof leads and compare the filing queue with one upstream tree. Read-only remotely."""
import argparse
import datetime as dt
import fcntl
import json
import re
import subprocess
import time
from urllib.parse import quote

import discovery
import filing
import inventory as ledger
import on_main
import pace
import status
import wiki_leads

ROOT = pace.ROOT
REPO = ROOT.parent / 'open-math-agents'
CACHE = ROOT / '.oma/pipeline.json'
PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")


def git(*args):
    return subprocess.run(['git', '--no-lazy-fetch', '-C', str(REPO), *args], check=True,
                          capture_output=True, text=True, timeout=30).stdout.strip()


def snapshot(live):
    if live:
        pinned = on_main.native_main_tree(on_main.EXACT_FOLDERS, git_repo=REPO)
        if not pinned:
            raise SystemExit('Live tree unavailable. Run without --live to screen offline.')
        return pinned[0], pinned[2]
    commit = git('rev-parse', '--verify', 'upstream/main^{commit}')
    tree = on_main.snapshot_tree(REPO, commit, on_main.EXACT_FOLDERS)
    if tree is None:
        raise SystemExit('Local upstream tree unavailable')
    return commit, tree


def one_open(directory, statements=None):
    seen = set()
    for path in sorted(directory.glob('one-open*.json'), key=lambda p: p.stat().st_mtime, reverse=True):
        payload = json.loads(path.read_text()).get('leads', {})
        for item in payload.get('items', []):
            root = item.get('problemId')
            if not root or root in seen:
                continue
            seen.add(root)
            leaves = item.get('leaves', [])
            if len(leaves) != 1 or leaves[0].get('claim') or item.get('openNeeded', 2) > 1:
                continue
            leaf = leaves[0]
            target = f"proofs/{leaf['node']}.lean"
            if (PATH.fullmatch(target) and leaf.get('file')
                    and re.fullmatch(r'(.+)\.R\d+\.H\d+', leaf['node'])
                    and leaf['file'] == 'reductions/' + leaf['node'].rsplit('.', 1)[0] + '.lean'):
                if statements is not None:
                    statements[target] = leaf.get('statement', '')
                yield target, leaf['file'], bool(leaf.get('ready')), len(leaf.get('statement', ''))


def excluded(text):
    """Recognize common first-column IDs, without matching incidental references in notes."""
    paths = set()
    text = re.sub(r'^- (?:\d{4}-\d\d-\d\d, |\*\*)([^\n]+)', r'| \1 |', text, flags=re.MULTILINE)
    for cell in re.findall(r'^\|\s*([^|\n]+)\|', text, re.MULTILINE):
        paths.update(re.findall(r"\((proofs/[\w.'-]+\.lean)\)", cell))
        match = re.match(r'^[`*\[]*(MO[ -]?\d+|(?:oeis-)?A\d+)\b(?:[ .]+(R\d+(?:\.H\d+\.R\d+)*\.H\d+))?',
                         cell.strip(), re.IGNORECASE)
        if match:
            name = re.sub(r'^mo[ -]?', 'mo-', match[1].lower())
            name = re.sub(r'^a', 'oeis-a', name)
            paths.add(f"proofs/{name}{'.' + match[2].upper() if match[2] else ''}.lean")
    return paths


def rank(tree, recent, leaves, skip):
    reduced = {re.sub(r'\.R\d+\.lean$', '.lean', path.replace('reductions/', 'statements/'))
               for path in tree if path.startswith('reductions/')}
    roots, closures = {}, {}
    for path in tree:
        if not path.startswith('statements/') or not PATH.fullmatch(path):
            continue
        target = path.replace('statements/', 'proofs/')
        if target in tree or target in skip:
            continue
        familiar = path.startswith(('statements/mo-', 'statements/oeis-'))
        roots[target] = (path not in recent, not familiar, path in reduced, recent.get(path, 0), target)
    for target, parent, ready, length in leaves:
        if (parent not in tree or target in tree or target in skip or target in roots
                or any(p in tree for p in on_main.proof_ancestors(target))):
            continue
        familiar = target.startswith(('proofs/mo-', 'proofs/oeis-'))
        closures[target] = (not familiar, not ready, parent not in recent, length or 10**9, target)
    return [[p for p in sorted(group, key=group.get)] for group in (roots, closures)]


def inventory(text):
    waiting = status.section(text, 'Waiting on the platform')
    paths = set(re.findall(r"^\|\s*\[[^\]]+\]\(((?:proofs|reductions)/[\w.'-]+\.lean)\)",
                           waiting, re.MULTILINE))
    paths.update(f'{folder}/{name}.lean' for name in status.checked_rows(text)
                 for folder in ('proofs', 'reductions') if (ROOT / folder / f'{name}.lean').is_file())
    return sorted(p for p in paths if PATH.fullmatch(p))


def chunks(paths):
    group = []
    for path in dict.fromkeys(paths):
        if not PATH.fullmatch(path):
            raise ValueError(f'Invalid path {path}')
        if len(group) >= 200 or len(quote(','.join([*group, path]), safe='')) > 7400:
            yield group
            group = []
        group.append(path)
    if group:
        yield group


def queue(paths):
    answers = {}
    for group in chunks(paths):
        diagnostics = {}
        data = status.site_receipts(group, diagnostics)
        if not data or not data.get('enabled') or not data.get('live'):
            print('Queue unavailable or inactive. Remaining paths unknown.', diagnostics)
            break
        for path in group:
            item = data['earliest'].get(path)
            answers[path] = f"#{item['seq']} @{item['handle']}" if item else 'no pending receipt'
    return answers


def state(path, tree, answers):
    if path in tree:
        local = ROOT / path
        exact = local.is_file() and on_main.blob_id(local.read_bytes()) == tree[path]
        return ('same bytes on main ' if exact else 'other or unverified bytes on main ') + tree[path]
    for parent in on_main.proof_ancestors(path):
        if parent in tree:
            return f'covered by {parent} {tree[parent]}'
    return answers.get(path, 'queue unknown')


def review_enclosing_prs(tracked, tree):
    """Report leads for manual review separately from exact receipt observations."""
    descendants = {}
    for path in tracked:
        ancestors = list(on_main.proof_ancestors(path))
        if path in tree or any(parent in tree for parent in ancestors):
            continue
        for parent in ancestors:
            descendants.setdefault(parent, []).append(path)
    for group in chunks(descendants):
        prs = discovery.pending(group, CACHE.parent, dt.datetime.now(dt.timezone.utc))
        if prs is None:
            print('Enclosing PR check incomplete. Recheck before filing.')
            break
        for parent, number in prs.items():
            if number:
                print(f'REVIEW enclosing PR #{number} on {parent} affects', *descendants[parent])


def scan(args):
    previous = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    commit, tree = snapshot(args.live)
    print('Live' if args.live else 'Local', commit, '— screening only. Check PRs, desk and all six screens.')
    plan = ledger.plan(ROOT / 'PLAN.md')
    tracked = sorted(set(inventory(plan)) | set(ledger.read(ROOT)))
    paths = {p: sha for p, sha in tree.items() if p.startswith(('statements/', 'reductions/'))}
    baseline = previous.get('inputs')
    if baseline is None and args.live:
        baseline = on_main.snapshot_tree(REPO, git('rev-parse', 'upstream/main'), ('statements', 'reductions'))
    changed = []
    if args.live and baseline is not None:
        changed = sorted((p for p in paths if paths[p] != baseline.get(p)),
                         key=lambda p: (not p.startswith('statements/'), p))
    recent = git('log', '--min-parents=1', '-100', '--format=', '--name-only', '--diff-filter=A',
                 'upstream/main', '--', 'statements', 'reductions').splitlines()
    priority = list(dict.fromkeys([*changed, *previous.get('recent', []), *recent]))[:5000]
    skip = set(tracked) | filing.recorded_paths(ROOT / 'SINGLES.md')
    skip.update(pace.receipts(ROOT / '.oma/site-receipts.tsv', 0))
    prior = (ROOT / 'CANDIDATES-dropped.md').read_text() + '\n' + status.section(plan, 'Parked') + '\n' + status.section(plan, 'Skipped')
    skip.update(excluded(prior))
    skip.update(re.findall(r'\bTimer: ([^\s]+)', plan))
    active = (ROOT / 'LEADS-ACTIVE.md').read_text()
    skip.update(excluded(active))
    skip.update(excluded((ROOT / 'CANDIDATES.md').read_text()))
    skip.update(pace.exclusions(pace.read(pace.JOURNAL), int(time.time())))
    if args.live:
        wiki = wiki_leads.read_leads(wiki_leads.CACHE_DIRECTORY, 'one-open')
        print('Wiki first page', wiki['source'], wiki.get('observed_utc', ''), 'other pages cached')
    statements = {}
    groups = rank(tree, {p: i for i, p in enumerate(priority)}, one_open(wiki_leads.CACHE_DIRECTORY, statements), skip)
    # Reserve part of each page for overlooked roots, even during a flood of new statements.
    old, new = [], []
    recent_set = set(priority)
    for path in groups[0]:
        (new if path.replace('proofs/', 'statements/') in recent_set else old).append(path)
    # Break lexical MO/large-ID runs so older OEIS leads get seen on the first page.
    def mix(pool):
        familiar = interleave([p for p in pool if p.startswith('proofs/mo-')],
                              [p for p in pool if p.startswith('proofs/oeis-')])
        return familiar + [p for p in pool if not p.startswith(('proofs/mo-', 'proofs/oeis-'))]
    # A stable daily sample avoids showing the same low-numbered sequences on every page.
    salt = dt.datetime.now(dt.timezone.utc).date().isoformat()
    old.sort(key=lambda path: on_main.blob_id((salt + path).encode()))
    groups[0] = interleave(mix(new), mix(old))
    observed = int(time.time())
    answers = queue(tracked) if args.live else {}
    if args.live:
        review_enclosing_prs(tracked, tree)
    leads, blocks = shortlist(groups, statements, tree, args, previous, observed)
    states = {p: state(p, tree, answers) for p in tracked}
    print('Inventory', len(states), 'tracked. Queue absence alone never confirms a merge.')
    for path, value in states.items():
        if args.all or not args.live or previous.get('states', {}).get(path) != value:
            print(path, value)
    if args.live:
        print(len(changed), 'new or changed inputs since baseline')
        discovery.pr_times(ROOT)
        for path in changed[:args.limit]:
            print('INPUT', path)
        polls = {p: [match[1], observed] for p, value in states.items()
                 if (match := re.fullmatch(r'#(\d+) @ddanila', value))}
        temporary = CACHE.with_suffix('.tmp')
        temporary.write_text(json.dumps(polls))
        temporary.replace(CACHE.with_name('pipeline-polls.json'))
        temporary.write_text(json.dumps({'commit': commit, 'observed': observed, 'inputs': paths,
                                         'recent': priority, 'states': states, 'changed': changed,
                                         'leads': leads, 'blocks': blocks}))
        temporary.replace(CACHE)
    for row in leads:
        print(row['screen'].upper(), row['lane'], row['path'], ', '.join(row['signals']),
              'examples', *row['examples'])


def interleave(new, old):
    result = []
    for i in range(max((len(new)+1)//2, len(old))):
        result.extend(new[2*i:2*i+2])
        result.extend(old[i:i+1])
    return result


def shortlist(groups, statements, tree, args, previous, observed):
    live = args.live
    recent = discovery.recent_files() if live else None
    blocks = {p: item for p, item in previous.get('blocks', {}).items() if item['until'] > observed}
    pages = [[p for p in group if p not in blocks][args.offset:] for group in groups]
    index = discovery.proof_index(ROOT)
    candidates = [[], []]
    width = max(30, args.limit * 3)
    for page in range(args.pages if live else 1):
        selections = [g[page*width:(page+1)*width] if sum(r['screen'] == 'screen' for r in rows) < args.limit else []
                      for g, rows in zip(pages, candidates, strict=True)]
        checks = {p: discovery.competition_paths(p, tree, recent) for group in selections for p in group}
        paths = list(dict.fromkeys(q for targets in checks.values() for q in targets))
        if not paths:
            break
        prs = {}
        if live:
            for chunk in chunks(paths):
                result = discovery.pending(chunk, CACHE.parent, dt.datetime.now(dt.timezone.utc))
                if result is None:
                    break
                prs.update(result)
        receipts = queue([p for p in paths if not prs.get(p)]) if live else {}
        for lane, group, rows in zip(('root', 'closure'), selections, candidates, strict=True):
            labels = {p: discovery.classify(p, receipts, prs, recent, checks[p]) for p in group}
            if lane == 'root':
                wanted = [p for p, label in labels.items() if label in ('screen', 'unknown')]
                statements.update(discovery.sources(tree, wanted, CACHE.parent / 'statements', live))
            for path, label in labels.items():
                if label not in ('screen', 'unknown'):
                    blocks[path] = {'reason': label, 'until': observed + 7200}
                    continue
                rank_info = discovery.assess(path, statements.get(path), index)
                if label == 'screen':
                    if not statements.get(path):
                        label = 'unknown'
                    elif rank_info['score'] < 0 or set(rank_info['signals']).intersection(
                            {'major conjecture', 'unbounded or long', 'substantial infrastructure'}):
                        label = 'research'
                rows.append({'path': path, 'screen': label, 'lane': lane, **rank_info})
        if recent is None or any(key not in prs or (not prs[key] and key not in receipts) for key in paths):
            break
    target = CACHE.with_name('techniques.json')
    temp = target.with_suffix('.tmp')
    temp.write_text(json.dumps(index, indent=2))
    temp.replace(target)
    leads = []
    order = {'screen': 0, 'research': 1, 'unknown': 2}
    for rows in candidates:
        rows.sort(key=lambda row: (order[row['screen']], -row['score']))
        leads.extend(rows[:args.limit])
    print('Blocked paths cached:', len(blocks), 'SCREEN requires all six checks. UNKNOWN needs live evidence.')
    return leads, blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', action='store_true', help='refresh upstream tree, wiki and earliest receipts')
    parser.add_argument('--all', action='store_true', help='include unchanged pending states')
    parser.add_argument('--limit', type=int, default=10)
    parser.add_argument('--pages', type=int, default=3, help='maximum candidate pages per live scan')
    parser.add_argument('--offset', type=int, default=0)
    args = parser.parse_args()
    if not 1 <= args.limit <= 40 or args.offset < 0 or not 1 <= args.pages <= 5:
        parser.error('limit must be 1..40 and offset nonnegative, pages 1..5')
    CACHE.parent.mkdir(exist_ok=True)
    with CACHE.with_suffix('.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error('another scan is running')
        scan(args)


if __name__ == '__main__':
    main()
