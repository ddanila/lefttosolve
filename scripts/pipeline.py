"""Rank proof leads and compare the filing queue with one upstream tree. Read-only remotely."""
import argparse
import fcntl
import json
import re
import subprocess
import time
from urllib.parse import quote

import filing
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


def one_open(directory):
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
                yield target, leaf['file'], bool(leaf.get('ready')), len(leaf.get('statement', ''))


def excluded(text):
    """Recognize common first-column IDs, without matching incidental references in notes."""
    paths = set()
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


def scan(args):
    previous = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    commit, tree = snapshot(args.live)
    print('Live' if args.live else 'Local', commit, '— screening only. Check PRs, desk and all six screens.')
    plan = (ROOT / 'PLAN.md').read_text()
    tracked = inventory(plan)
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
    active = (ROOT / 'LEADS-ACTIVE.md').read_text() + '\n' + prior
    skip.update(excluded('\n'.join('| ' + label + ' |' for label in re.findall(
        r'^- \*\*([^*]+)', active, re.MULTILINE))))
    skip.update(e['target'] for e in pace.read(pace.JOURNAL) if e['op'] == 'start')
    if args.live:
        wiki = wiki_leads.read_leads(wiki_leads.CACHE_DIRECTORY, 'one-open')
        print('Wiki first page', wiki['source'], wiki.get('observed_utc', ''), 'other pages cached')
    groups = rank(tree, {p: i for i, p in enumerate(priority)}, one_open(wiki_leads.CACHE_DIRECTORY), skip)
    pool = [p for group in groups for p in group[args.offset:args.offset+2*args.limit]]
    observed = int(time.time())
    answers = queue([*tracked, *pool]) if args.live else {}
    states = {p: state(p, tree, answers) for p in tracked}
    print('Inventory', len(states), 'tracked. Queue absence alone never confirms a merge.')
    for path, value in states.items():
        if args.all or not args.live or previous.get('states', {}).get(path) != value:
            print(path, value)
    if args.live:
        print(len(changed), 'new or changed inputs since baseline')
        for path in changed[:args.limit]:
            print('INPUT', path)
        polls = {p: [match[1], observed] for p, value in states.items()
                 if (match := re.fullmatch(r'#(\d+) @ddanila', value))}
        temporary = CACHE.with_suffix('.tmp')
        temporary.write_text(json.dumps(polls))
        temporary.replace(CACHE.with_name('pipeline-polls.json'))
        temporary.write_text(json.dumps({'commit': commit, 'observed': observed, 'inputs': paths,
                                         'recent': priority, 'states': states, 'changed': changed}))
        temporary.replace(CACHE)
    for label, group in zip(('ROOT', 'POSSIBLE CLOSURE'), groups, strict=True):
        shown = 0
        for path in group[args.offset:args.offset+2*args.limit]:
            if answers.get(path, '').startswith('#'):
                continue
            print(label, path, answers.get(path, 'queue unknown'))
            shown += 1
            if shown == args.limit:
                break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', action='store_true', help='refresh upstream tree, wiki and earliest receipts')
    parser.add_argument('--all', action='store_true', help='include unchanged pending states')
    parser.add_argument('--limit', type=int, default=10)
    parser.add_argument('--offset', type=int, default=0)
    args = parser.parse_args()
    if not 1 <= args.limit <= 40 or args.offset < 0:
        parser.error('limit must be 1..40 and offset nonnegative')
    CACHE.parent.mkdir(exist_ok=True)
    with CACHE.with_suffix('.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error('another scan is running')
        scan(args)


if __name__ == '__main__':
    main()
