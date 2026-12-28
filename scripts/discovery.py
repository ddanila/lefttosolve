"""Read-only competition screens and local Lean technique matching."""
import datetime as dt
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path
from urllib.parse import urlencode

import batch_map
import on_main
import site_submit

TECHNIQUES = {
    'finite': r'\b(?:Fin|Finset|Fintype|decide|interval_cases|fin_cases)\b',
    'arithmetic': r'\b(?:Nat|Int|omega|norm_num|linarith|nlinarith)\b|[ℕℤ]',
    'modular': r'\b(?:ModEq|ZMod|dvd|zify)\b|%|∣',
    'polynomial': r'\b(?:Polynomial|ring|ring_nf|field_simp)\b',
    'induction': r'\b(?:induction|strong_induction_on|Nat.rec)\b',
    'sets': r'\b(?:Set|subset|ext|SetLike)\b|⊆',
    'witness': r'∃|\b(?:Exists|use|counterexample)\b',
}
HARD = r'\b(?:Infinite|Tendsto|limsup|IsBigO|atTop|Asymptotics)\b|∀\s*ε'


def tags(text):
    return [name for name, pattern in TECHNIQUES.items() if re.search(pattern, text)]


def proof_index(root):
    """Examples are local references. Do not infer platform credit or checker success."""
    index = {}
    for path in sorted((root / 'proofs').glob('*.lean')):
        raw = path.read_text()
        if 'OMA.solution' not in raw or re.search(r'\b(?:sorry|admit)\b', raw):
            continue
        index[str(path.relative_to(root))] = {'tags': tags(raw), 'size': len(raw)}
    return index


def assess(path, text, index):
    if not text:
        return {'score': -1, 'signals': ['source unavailable'], 'examples': []}
    # Match the obligation itself, ignoring explanatory prose and unrelated helper declarations.
    body = re.split(r'(?m)^theorem\s+(?:main|OMA\.solution)\b', text)[-1].split(':= by')[0]
    signals = tags(body)
    score = int(len(body) < 250) + int('modular' in signals)
    if 'witness' in signals and '∀' not in body:
        score += 3
    if re.search(r'Fin +[0-9]|(?:≤|<) *[0-9]+|Finset\.range +[0-9]', body):
        score += 2
        signals.append('numerical bound')
    if 'arithmetic' in signals and len(body) < 150:
        score += 1
    if re.search(r'Computability|ContDiff|Ultrafilter|shannonCapacity|∃.*∀.*encard', body, re.DOTALL):
        signals.append('substantial infrastructure')
        score -= 5
    score -= min(4, body.count('∀') + body.count('∃')) // 2
    if re.search(HARD, text) or len(text) > 4500:
        signals.append('unbounded or long')
        score -= 4
    if re.search(r'P_ne_NP|RiemannHypothesis|GoldbachConjecture', path):
        score -= 10
        signals.append('major conjecture')

    def key(other):
        return (-len(set(index[other]['tags']).intersection(signals)), index[other]['size'], other)
    examples = sorted((p for p in index if p != path and key(p)[0] < 0), key=key)
    return {'score': score, 'signals': signals, 'examples': examples[:2]}


def sources(tree, paths, cache, live, *, revision=None):
    """Load verified statement blobs in one bounded Git fetch. Never execute Lean."""
    wanted = {p: tree[p.replace('proofs/', 'statements/')] for p in paths
              if p.replace('proofs/', 'statements/') in tree}
    cache.mkdir(parents=True, exist_ok=True)
    found = {}
    for sha in set(wanted.values()):
        file = cache / sha
        if file.is_file() and on_main.blob_id(data := file.read_bytes()) == sha:
            found[sha] = data
    # The lint checkout can already have an exact copy, even while GitHub is down.
    for path, sha in wanted.items():
        if sha in found:
            continue
        try:
            data = (cache.parent / 'upstream-lint' / path.replace('proofs/', 'statements/')).read_bytes()
        except OSError:
            continue
        if len(data) <= 512 * 1024 and on_main.blob_id(data) == sha:
            found[sha] = data
    missing = set(wanted.values()) - found.keys()
    if live and missing:
        recovered = {}
        with tempfile.TemporaryDirectory() as repo:
            if on_main.bounded_read(['git', 'init', '--quiet', '--bare', repo]) is not None:
                recovered = on_main.native_blobs(repo, missing) or {}
        # Discovery can use individual verified statements even when the bundle fails.
        if not recovered and revision and re.fullmatch('[0-9a-f]{40}', revision):
            pending = {p.replace('proofs/', 'statements/'): h for p, h in wanted.items() if h in missing}
            recovered = on_main.pinned_raw_blobs(revision, dict(list(pending.items())[:12]), partial=True)
        for sha, data in recovered.items():
            if sha in missing and len(data) <= 512 * 1024 and on_main.blob_id(data) == sha:
                (cache / sha).write_bytes(data)
                found[sha] = data
    return {p: found[h].decode(errors='replace') for p, h in wanted.items() if h in found}


def pending(paths, directory, now):
    """Positive evidence blocks work. A stale or incomplete query cannot clear a path."""
    retry = directory / 'pending-retry'
    if until := site_submit.read_cooldown(retry, now):
        print('Pending PR lookup deferred until', until)
        return None
    headers = {}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            header = Path(tmp) / 'headers'
            result = site_submit.curl('--connect-timeout', '5', '--max-time', '12', '--fail',
                                      '--dump-header', str(header), '--get', on_main.SITE + '/api/pending',
                                      '--data-urlencode', 'view=earliest', '--data-urlencode', 'by=ddanila',
                                      '--data-urlencode', 'paths=' + ','.join(paths), timeout=14)
            headers = site_submit.response_headers(header)
            # Ignore interim responses and never log cookies or the response body.
            codes = re.findall(r'^HTTP/\S+ (\d{3})\b', header.read_text(errors='replace'), re.M) if header.exists() else []
        if headers.get('retry-after') or headers.get('x-ratelimit-remaining') == '0':
            site_submit.write_cooldown(retry, 300, headers.get('retry-after', ''), headers.get('x-ratelimit-reset', ''))
        if result.returncode:
            status = f'HTTP {codes[-1]}, ' if codes else ''
            raise ValueError(f'pending PR service unavailable ({status}curl exit {result.returncode})')
        data = json.loads(result.stdout)
        snapshot = dt.datetime.fromisoformat(data['asOf'])
        age = now - snapshot
        if not -120 <= age.total_seconds() <= 1800:
            raise ValueError(f'stale PR feed (as of {snapshot.isoformat()}, age {age.total_seconds():.0f}s)')
        items = data['earliest']
        if not isinstance(items, dict) or any(
                p not in paths or not isinstance(row, dict) or type(row.get('pr')) is not int
                for p, row in items.items()):
            raise ValueError('invalid pending PR record')
        return {p: items[p]['pr'] if p in items else None for p in paths}
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        site_submit.write_cooldown(retry, 120, headers.get('retry-after', ''), headers.get('x-ratelimit-reset', ''))
        print('Pending PR lookup incomplete:', exc, headers, 'retry after', site_submit.read_cooldown(retry, now))
        return None


def _recent_page(size, cursor=None, *, timeout=15):
    after = '' if cursor is None else ',after:' + json.dumps(cursor)
    query = """{repository(owner:"lefttosolve2",name:"open-math-agents"){
        pullRequests(states:OPEN,first:%d%s,orderBy:{field:CREATED_AT,direction:DESC}){
          pageInfo{hasNextPage endCursor}
          nodes{number headRefOid baseRefOid files(first:5){totalCount pageInfo{hasNextPage endCursor} nodes{path}}}}}}""" % (size, after)
    return on_main.gh_json('graphql', timeout=timeout, fields=('-f', 'query=' + query), label='DISCOVERY')


def _batch_paths(row, deadline, *, check_changes=False):
    """Read the remaining files only while the same open PR and diff are visible."""
    files = row['files']
    total = files['totalCount']
    paths = set()
    deleted = set()
    cursors = set()
    while True:
        nodes = files['nodes']
        if files['totalCount'] != total or not nodes or len(paths) + len(nodes) > total:
            return None
        for item in nodes:
            path = item['path']
            if not isinstance(path, str) or not path or path in paths:
                return None
            paths.add(path)
            if check_changes:
                if item['changeType'] == 'DELETED':
                    deleted.add(path)
                elif item['changeType'] not in ('ADDED', 'MODIFIED', 'RENAMED', 'COPIED', 'CHANGED'):
                    return None
        info = files['pageInfo']
        if info['hasNextPage'] is False:
            return paths - deleted if len(paths) == total else None
        cursor = info['endCursor']
        if (info['hasNextPage'] is not True or not cursor or cursor in cursors or
                len(paths) >= total or time.monotonic() >= deadline):
            return None
        cursors.add(cursor)
        query = """{repository(owner:"lefttosolve2",name:"open-math-agents"){
            pullRequest(number:%d){state headRefOid baseRefOid %s files(first:100,after:%s){
              totalCount pageInfo{hasNextPage endCursor} nodes{path %s}}}}}""" % (
                  row['number'], 'number baseRefName changedFiles' if check_changes else '',
                  json.dumps(cursor), 'changeType' if check_changes else '')
        result = on_main.gh_json('graphql', fields=('-f', 'query=' + query), label='DISCOVERY')
        if not result or result.get('errors'):
            return None
        current = result['data']['repository']['pullRequest']
        if check_changes and any(current[k] != row[k] for k in ('number', 'baseRefName', 'changedFiles')):
            return None
        if current['state'] != 'OPEN' or any(
                not row[key] or current[key] != row[key] for key in ('headRefOid', 'baseRefOid')):
            return None
        files = current['files']


def _rest_diff(number, refs, deadline):
    """Recover a small diff between the open-PR sample and a second revision check."""
    def read(suffix):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        return on_main.gh_json(f'repos/{on_main.UPSTREAM}/pulls/{number}{suffix}',
                               timeout=min(5, remaining), label='DISCOVERY')

    files = read('/files?per_page=100')
    if not isinstance(files, list) or not 1 <= len(files) <= 100:
        return None
    paths = {item['filename'] for item in files}
    if len(paths) != len(files) or not all(isinstance(p, str) and p for p in paths):
        return None
    current = read('')
    if (not current or current['number'] != number or current['state'] != 'open'
            or not all(refs) or (current['head']['sha'], current['base']['sha']) != refs
            or type(current['changed_files']) is not int or current['changed_files'] != len(paths)):
        return None
    return paths


def _recent_by_number(deadline):
    """Avoid the expensive open-PR connection by resolving a REST sample by ID."""
    if time.monotonic() >= deadline:
        return None
    sample = on_main.gh_json(
        f'repos/{on_main.UPSTREAM}/pulls?state=open&sort=created&direction=desc&per_page=40',
        label='DISCOVERY')
    if not isinstance(sample, list) or len(sample) != 40:
        return None
    refs = {}
    try:
        for pr in sample:
            n = pr['number']
            if type(n) is not int or n <= 0 or n in refs or pr['state'] != 'open':
                return None
            refs[n] = (pr['head']['sha'], pr['base']['sha'])
        numbers = list(refs)
        found = {}
        groups = [numbers[i:i+5] for i in range(0, 40, 5)]
        rescued = False
        while groups:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return None
            group = groups.pop(0)
            parts = ['p%d:pullRequest(number:%d){number state headRefOid baseRefOid '
                     'files(first:5){totalCount pageInfo{hasNextPage endCursor} nodes{path}}}'
                     % (n, n) for n in group]
            query = ('{repository(owner:"lefttosolve2",name:"open-math-agents"){' +
                     ' '.join(parts) + '}}')
            response = on_main.gh_json('graphql', fields=('-f', 'query=' + query),
                                       timeout=min(6, remaining), label='DISCOVERY')
            # A single slow diff can time out the whole group. Split only
            # transport failures once, retaining the pinned REST sample.
            if response is None and len(group) == 5:
                groups[:0] = [group[:2], group[2:]]
                continue
            # Rescue just one failed subgroup, never fan out across all 40 PRs.
            if response is None and not rescued:
                rescued = True
                for n in group:
                    paths = _rest_diff(n, refs[n], deadline)
                    if paths is None:
                        return None
                    found.update(dict.fromkeys(paths, n))
                continue
            if not response or response.get('errors'):
                return None
            rows = response['data']['repository']
            for n in group:
                row = rows[f'p{n}']
                if (row['number'] != n or row['state'] != 'OPEN' or not all(refs[n]) or
                        (row['headRefOid'], row['baseRefOid']) != refs[n]):
                    return None
                paths = _batch_paths(row, deadline)
                if paths is None:
                    return None
                for path in paths:
                    found[path] = n
        return found
    except (TypeError, KeyError, AttributeError):
        return None


def recent_files():
    """Read 40 recent PRs. Try smaller pages then direct lookups on transport failure."""
    response = _recent_page(40)
    paged = response is None
    deadline = time.monotonic() + 45
    if paged:
        # gh_json checks the shared throttle before every read.
        # Reserve about 40 seconds for REST and eight direct GraphQL reads
        # if the same connection also stalls with the smaller page.
        response = _recent_page(5, timeout=5)
        if response is None:
            return _recent_by_number(deadline)
    found, seen = {}, set()
    try:
        for page in range(8):
            if not response or response.get('errors'):
                return None
            connection = response['data']['repository']['pullRequests']
            rows = connection['nodes']
            for row in rows:
                number = row['number']
                if number in seen:
                    return None
                paths = _batch_paths(row, deadline)
                if paths is None:
                    return None
                seen.add(number)
                for path in paths:
                    found[path] = number
            info = connection['pageInfo']
            if info['hasNextPage'] is False or len(seen) == 40:
                return found
            if (not paged or info['hasNextPage'] is not True or len(rows) != 5 or
                    not info['endCursor'] or page == 7 or time.monotonic() >= deadline):
                return None
            response = _recent_page(5, info['endCursor'])
    except (TypeError, KeyError, AttributeError):
        return None


def _rest_search_files(root, deadline, found):
    """Keep verified paths even if a later PR fails. Return whether all were checked."""
    def read(path, fields=()):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return None
        return on_main.gh_json(path, timeout=min(8, remaining), fields=fields, label='PR SEARCH')

    query = urlencode({'q': f'repo:{on_main.UPSTREAM} is:pr is:open {root}', 'per_page': 5})
    try:
        page = read('search/issues?' + query)
        total, items = page['total_count'], page['items']
        if (page['incomplete_results'] is not False or type(total) is not int or
                not isinstance(items, list) or len(items) != total or total > 5):
            return False
        seen = set()
        for item in items:
            number = item['number']
            if (type(number) is not int or number <= 0 or number in seen or
                    item['state'] != 'open' or not item['pull_request']):
                return False
            seen.add(number)
            # Request filenames alone. REST /files also computes patches and
            # can fail for a PR that is readable by number through GraphQL.
            query = """{repository(owner:"lefttosolve2",name:"open-math-agents"){
              pullRequest(number:%d){number state headRefOid baseRefOid
                files(first:5){totalCount pageInfo{hasNextPage endCursor} nodes{path}}}}}""" % number
            response = read('graphql', ('-f', 'query=' + query))
            if not response or response.get('errors'):
                return False
            row = response['data']['repository']['pullRequest']
            if (row['number'] != number or row['state'] != 'OPEN' or
                    not row['headRefOid'] or not row['baseRefOid']):
                return False
            paths = _batch_paths(row, deadline)
            if paths is None:
                return False
            found.update(dict.fromkeys(paths, number))
        return True
    except (TypeError, KeyError, AttributeError):
        return False


def _by_root(targets):
    groups = {}
    for path in targets:
        stem = Path(path).stem
        if Path(path).parent.name == 'reductions':
            stem = re.sub(r'\.R[0-9]+$', '', stem)
        root = re.sub(r'(?:\.R[0-9]+\.H[0-9]+)+$', '', stem)
        groups.setdefault(root, set()).add(path)
    return groups


def check_batch_map(targets, found, complete, cache):
    """Recheck the files of related batch PRs whose titles can miss the entire root.

    The merger's map is a hint. It never establishes coverage or clears an
    incomplete search. Keep verified files even if a different check fails.
    """
    if not targets:
        return found, complete
    listing = batch_map.load(cache, int(time.time()))
    if listing is None:
        print('Shared batch map unavailable. Check batch PRs manually.')
        return found, set()
    groups = _by_root(targets)
    hits = {}
    for number, paths in listing.items():
        related = groups.keys() & _by_root(p for p in paths if p.partition('/')[0] in on_main.EXACT_FOLDERS
                                           and p.endswith('.lean'))
        if related:
            hits[number] = set().union(*(groups[r] for r in related))
    confirmed = set()
    numbers = sorted(hits)
    deadline = time.monotonic() + 30
    for i in range(0, len(numbers), 6):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            break
        group = numbers[i:i+6]
        fields = ' '.join(
            'p%d:pullRequest(number:%d){number state baseRefName headRefOid baseRefOid changedFiles '
            'files(first:100){totalCount pageInfo{hasNextPage endCursor} nodes{path changeType}}}'
            % (n, n) for n in group)
        query = '{repository(owner:"lefttosolve2",name:"open-math-agents"){' + fields + '}}'
        response = on_main.gh_json('graphql', fields=('-f', 'query=' + query),
                                   timeout=min(remaining, 8), label='BATCH MAP')
        for n in group:
            try:
                if not response or response.get('errors'):
                    break
                pr = response['data']['repository'][f'p{n}']
                if (pr['number'] != n or pr['state'] not in ('OPEN', 'CLOSED', 'MERGED')
                        or not pr['baseRefName']):
                    continue
                if pr['state'] == 'OPEN' and pr['baseRefName'] == 'main':
                    if (not pr['headRefOid'] or not pr['baseRefOid']
                            or pr['changedFiles'] != pr['files']['totalCount']):
                        continue
                    paths = _batch_paths(pr, deadline, check_changes=True)
                    if paths is None:
                        continue
                    for path in paths:
                        found.setdefault(path, n)
                confirmed.add(n)
            except (KeyError, TypeError, AttributeError):
                continue
    for n in hits.keys() - confirmed:
        complete.difference_update(hits[n])
    print(f'Batch map: checked {len(confirmed)}/{len(hits)} matching PRs against GitHub.')
    return found, complete


def search_files(targets):
    """Supplement the recent sample with older PRs mentioning each root.

    Return verified filenames and targets with a complete search response.
    Search is indexed, so even complete responses are only preliminary.
    """
    groups = _by_root(targets)
    found, complete = {}, set()
    deadline = time.monotonic() + 45
    roots = list(groups)
    batches = [roots[i:i+5] for i in range(0, len(roots), 5)]
    # Revisit busy roots after the first page of every group. A single
    # popular problem must not consume the entire search window.
    totals, seen, cursors = {}, {}, {}
    fallback = None
    while batches:
        if time.monotonic() >= deadline:
            break
        batch = batches.pop(0)
        parts = []
        for i, root in enumerate(batch):
            search = f'repo:lefttosolve2/open-math-agents is:pr is:open {root}'
            after = ',after:' + json.dumps(cursors[root][-1]) if root in cursors else ''
            parts.append('''r%d:search(type:ISSUE,first:5,query:%s%s){
              issueCount pageInfo{hasNextPage endCursor} nodes{... on PullRequest{number state headRefOid baseRefOid
                files(first:5){totalCount pageInfo{hasNextPage endCursor} nodes{path}}}}}''' % (
                    i, json.dumps(search), after))
        result = on_main.gh_json('graphql', fields=('-f', 'query={' + ' '.join(parts) + '}'),
                                 label='PR SEARCH')
        if isinstance(result, dict) and result.get('errors'):
            # A gateway failure can also arrive as a GraphQL error envelope.
            result = None
        if result is None and len(batch) > 1:
            # Large diffs can time out even when the search index works.
            # Retry each root once, still subject to the deadline and cooldown.
            batches[:0] = [[root] for root in batch]
            continue
        if result is None and not fallback and batch[0] not in cursors:
            fallback = batch[0]
        if not isinstance(result, dict):
            continue
        for i, root in enumerate(batch):
            try:
                connection = result['data'][f'r{i}']
                rows = connection['nodes']
                total = connection['issueCount']
                numbers = seen.setdefault(root, set())
                if (type(total) is not int or total != totals.setdefault(root, total)
                        or not isinstance(rows, list) or len(numbers) + len(rows) > total):
                    continue
                for row in rows:
                    number = row['number']
                    if (type(number) is not int or number <= 0 or
                            row['state'] != 'OPEN' or number in numbers):
                        break
                    paths = _batch_paths(row, deadline)
                    if paths is None:
                        break
                    numbers.add(number)
                    for path in paths:
                        found[path] = number
                else:
                    info = connection['pageInfo']
                    if info['hasNextPage'] is False and total == len(numbers):
                        complete.update(groups[root])
                    elif info['hasNextPage'] is True and rows and len(numbers) < total:
                        cursor = info['endCursor']
                        history = cursors.setdefault(root, [])
                        if isinstance(cursor, str) and cursor and cursor not in history:
                            history.append(cursor)
                            batches.append([root])
            except (TypeError, KeyError, AttributeError):
                continue
    # Finish the normal queue first. Spend only the remaining time on one root.
    if fallback and _rest_search_files(fallback, deadline, found):
        complete.update(groups[fallback])
    return found, complete


def competition_paths(target, tree, recent):
    """Check the next reduction of this node, without counting its landed parent."""
    prefix = target.removesuffix('.lean').replace('proofs/', 'reductions/') + '.R'
    index = 1
    while f'{prefix}{index}.lean' in tree:
        index += 1
    paths = [target, *on_main.proof_ancestors(target), f'{prefix}{index}.lean']
    # A recent batch can contain a higher-numbered alternative.
    for path in recent or {}:
        if (path.startswith(prefix) and path not in tree and path not in paths
                and re.fullmatch(r'[0-9]+\.lean', path[len(prefix):])):
            paths.append(path)
    return paths


def competition_reason(target, receipts, pending_prs, recent, paths):
    for path in paths:
        if number := pending_prs.get(path) or (recent or {}).get(path):
            return f'PR #{number} on {path}'
        if receipts.get(path, '').startswith('#'):
            return f'receipt {receipts[path]} on {path}'
    root = re.sub(r'(?:\.R[0-9]+\.H[0-9]+)+\.lean$', '.lean', target)
    statement = root.replace('proofs/', 'statements/')
    if recent and statement in recent:
        return f'pending statement PR #{recent[statement]} on {statement}'
    return None


def classify(target, receipts, pending_prs, recent, paths=None):
    if paths is None:
        paths = competition_paths(target, {}, recent)
    if reason := competition_reason(target, receipts, pending_prs, recent, paths):
        return reason
    if recent is None or any(p not in pending_prs or receipts.get(p) != 'no pending receipt'
                             for p in paths):
        return 'unknown'
    return 'screen'


def pr_times(root):
    """Use actual creation and merge times for our one-file PRs, never title matches."""
    cache = root / '.oma/pr-times.json'
    known = json.loads(cache.read_text()) if cache.exists() else {}
    singles = (root / 'SINGLES.md').read_text()
    paths = {n: p for p, n in re.findall(r"^- `([^\n`]+)` #(\d+),", singles, re.MULTILINE)}
    todo = [n for n in reversed(paths) if known.get(n, {}).get('state') not in ('MERGED', 'CLOSED')]
    for start in range(0, len(todo), 30):
        numbers = todo[start:start+30]
        fields = ' '.join(f'p{n}:pullRequest(number:{n})' +
                          '{createdAt mergedAt state author{login} files(first:1){totalCount nodes{path}}}'
                          for n in numbers)
        query = '{repository(owner:"lefttosolve2",name:"open-math-agents"){' + fields + '}}'
        result = on_main.gh_json('graphql', fields=('-f', 'query=' + query), label='PR TIMES')
        if not result or result.get('errors'):
            break
        for n in numbers:
            row = (result.get('data', {}).get('repository') or {}).get('p' + n)
            if (row and (row.get('author') or {}).get('login') == 'ddanila'
                    and row.get('files') == {'totalCount': 1, 'nodes': [{'path': paths[n]}]}):
                known[n] = {key: row[key] for key in ('createdAt', 'mergedAt', 'state')}
    temp = cache.with_suffix('.tmp')
    temp.write_text(json.dumps(known))
    temp.replace(cache)
    return known
