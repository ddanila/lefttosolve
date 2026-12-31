"""Rank proof leads and compare the filing queue with one upstream tree. Read-only remotely."""
import argparse
import csv
import datetime as dt
import fcntl
import gzip
import hashlib
import json
import re
import subprocess
import sys
import time
import zlib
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


def git(*args, repo=None):
    return subprocess.run(['git', '--no-lazy-fetch', '-C', str(repo or REPO), *args], check=True,
                          capture_output=True, text=True, timeout=30).stdout.strip()


REVIEW = ('content/open_review.json', 'content/community_review.json',
          'data/status_overrides.json', 'data/settled_elsewhere.json', 'data/settled_elsewhere')
HANDOUT_STOPS = 'data/settled_elsewhere/not_handed_out/list.json'


CATALOG = 'data/catalog.json'
SNAPSHOT = (*on_main.EXACT_FOLDERS, *REVIEW, CATALOG)


def catalog_roots(tree, pattern, excluded):
    sha = tree.get(CATALOG)
    raw = on_main.fetch_blob(sha, ROOT / '.oma/upstream-lint', local_only=True)
    if raw is None:
        raw = on_main.fetch_blob(sha, REPO, local_only=True)
    if raw is None or on_main.blob_id(raw) != sha:
        raise SystemExit('Pinned catalog unavailable locally. Refresh the upstream checkout.')
    reduced = {re.sub(r'\.R\d+\.lean$', '.lean', path.replace('reductions/', 'proofs/'))
               for path in tree if path.startswith('reductions/')}
    matches = {}
    for entry in json.loads(raw)['problems']:
        path = f"proofs/{entry['id']}.lean"
        if (entry['kind'] != 'open' or not PATH.fullmatch(path) or path in tree
                or path in excluded or path in reduced or path.replace('proofs/', 'statements/') in tree):
            continue
        declaration = ' '.join(entry['lean'].split())
        if declaration and pattern.search(declaration):
            matches[path] = declaration
    return matches


def settled_roots(tree, directory, *, revision=None):
    """Keep the upstream catalogue classification separate from temporary desk holds."""
    return lead_exclusions(tree, directory, revision=revision)[0]


def review_records(tree, directory, *, revision=None):
    """Return parsed upstream review files with verified blob IDs and unreadable paths."""
    verified = {}
    pending = {}
    cache = directory / '.oma' / 'review-cache'
    for path, sha in tree.items():
        if (path not in REVIEW and path != HANDOUT_STOPS
                and not re.fullmatch(r'data/settled_elsewhere/[^/]+\.json', path)):
            continue
        try:
            raw = (directory / path).read_bytes()
        except OSError:
            raw = b''
        if on_main.blob_id(raw) != sha:
            raw = on_main.fetch_blob(sha, REPO, local_only=True)
        if raw is None and re.fullmatch(r'[0-9a-f]{40}', sha):
            try:
                raw = (cache / sha).read_bytes()
            except OSError:
                pass
        if raw is None or on_main.blob_id(raw) != sha:
            pending[path] = sha
        else:
            verified[path] = raw
    if pending and revision:
        recovered = (on_main.native_blobs(REPO, pending.values())
                     or on_main.pinned_raw_blobs(revision, pending, partial=True) or {})
        # A large review file can fail on both transports. Limit REST
        # retries across the entire scan and honor the shared API cooldown.
        attempts = 0
        for path, sha in pending.items():
            raw = recovered.get(sha)
            if raw is None or on_main.blob_id(raw) != sha:
                if attempts >= 2 or not re.fullmatch(r'[0-9a-f]{40}', sha):
                    continue
                attempts += 1
                try:
                    raw = on_main.fetch_blob(sha)
                except (ValueError, TypeError):
                    continue
                if raw is None or on_main.blob_id(raw) != sha:
                    continue
            verified[path] = raw
            # Recheck the digest on every read, including interrupted writes.
            try:
                cache.mkdir(parents=True, exist_ok=True)
                (cache / sha).write_bytes(raw)
            except OSError as exc:
                print(f'Review cache write skipped: {exc}', file=sys.stderr)
    missing = sorted(pending.keys() - verified.keys())
    records = {}
    for path, raw in verified.items():
        try:
            data = json.loads(raw)
            if not isinstance(data, dict):
                raise ValueError
            if path == HANDOUT_STOPS and not isinstance(data.get('entries'), dict):
                raise ValueError
        except ValueError:
            missing.append(path)
            continue
        records[path] = data
    return records, missing


def lead_exclusions(tree, directory, *, revision=None):
    """Read the catalogue decisions and the desk's separate stop list at one pin."""
    records, missing = review_records(tree, directory, revision=revision)
    paused = records.pop(HANDOUT_STOPS, {}).get('entries', {})
    review, community, overrides, _, _ = REVIEW
    ids = set(records.get(review, {}).get('known', {}))
    if review in records:
        ids.update(set(records.get(community, {}).get('known', {})) - set(records[review].get('confirmed', {})))
    for path, data in records.items():
        if path.startswith('data/settled_elsewhere'):
            ids.update(data.get('entries', {}))
    ids.update(e['id'] for e in records.get(overrides, {}).get('entries', []) if e.get('status') == 'solved')
    if missing:
        print('Incomplete local review data. Check upstream manually:', *missing)
    return ({f'proofs/{name}.lean' for name in ids}, {f'proofs/{name}.lean' for name in paused})


def verified_listing(data, ref):
    """Check all Git tree bytes before treating an omitted path as absent."""
    if (not isinstance(data, dict) or data.get('truncated') is not False
            or data.get('sha') != ref or not isinstance(data.get('tree'), list)):
        return None
    body = bytearray()
    listing = {}
    modes = {'040000': 'tree', '160000': 'commit', '100644': 'blob',
             '100755': 'blob', '120000': 'blob'}
    for item in data['tree']:
        if not isinstance(item, dict):
            return None
        name, sha, mode, kind = (item.get(k) for k in ('path', 'sha', 'mode', 'type'))
        if (not isinstance(name, str) or name in ('', '.', '..') or '/' in name or '\0' in name
                or name in listing or not isinstance(sha, str) or not re.fullmatch('[0-9a-f]{40}', sha)
                or not isinstance(mode, str) or mode not in modes or modes[mode] != kind):
            return None
        listing[name] = (kind, sha)
        body.extend(f"{mode.lstrip('0')} {name}\0".encode() + bytes.fromhex(sha))
    return listing if tree_digest(body) == ref else None


def tree_digest(body):
    return hashlib.sha1(f'tree {len(body)}\0'.encode() + body).hexdigest()


def save_listing(saved, data):
    try:
        saved.parent.mkdir(parents=True, exist_ok=True)
        tmp = saved.with_suffix('.tmp')
        with gzip.open(tmp, 'wt', compresslevel=1) as f:
            json.dump(data, f)
        tmp.replace(saved)
    except OSError as exc:
        print(f'Discovery cache write skipped: {exc}')


def cache_native_listings(cache, tree, revision=None):
    """Seed the API fallback. Only flat regular-file directories can match."""
    for folder in on_main.EXACT_FOLDERS:
        prefix = folder + '/'
        entries = sorted((p[len(prefix):], sha) for p, sha in tree.items() if p.startswith(prefix))
        if not entries or any('/' in name or not re.fullmatch('[0-9a-f]{40}', sha)
                              or not name.isascii() for name, sha in entries):
            continue
        body = b''.join(b'100644 ' + name.encode() + b'\0' + bytes.fromhex(sha)
                        for name, sha in entries)
        items = [dict(path=name, mode='100644', type='blob', sha=sha) for name, sha in entries]
        save_listing(cache / (folder + '.json.gz'),
                     dict(tree=items, sha=tree_digest(body), truncated=False, revision=revision))


def local_listing(ref):
    """Reuse an unchanged subtree even when neither clone has the live commit."""
    if not re.fullmatch('[0-9a-f]{40}', ref):
        return None
    for repo in (ROOT / '.oma/upstream-lint', REPO):
        if not (repo / '.git').exists():
            continue
        raw = on_main.bounded_read(
            ['git', '--no-lazy-fetch', '--no-replace-objects', '-C', str(repo),
             'ls-tree', '-z', ref], timeout=5)
        if raw is None or (raw and not raw.endswith(b'\0')):
            continue
        rows = []
        try:
            for entry in raw.decode().split('\0')[:-1]:
                metadata, path = entry.split('\t', 1)
                mode, kind, sha = metadata.split()
                rows.append(dict(mode=mode, type=kind, sha=sha, path=path))
        except ValueError:
            continue
        listing = verified_listing(dict(tree=rows, sha=ref, truncated=False), ref)
        if listing is not None:
            return listing
    return None


def comparison_batches(start, end, depth=0):
    """Split capped comparisons. A final directory hash must still verify every replay."""
    url = f'repos/{on_main.UPSTREAM}/compare/{start}...{end}?per_page=1'
    data = on_main.gh_json(url, timeout=45)
    if not isinstance(data, dict) or data.get('status') != 'ahead':
        return None
    base, files = data.get('merge_base_commit'), data.get('files')
    if not isinstance(base, dict) or base.get('sha') != start or not isinstance(files, list):
        return None
    count = data.get('ahead_by')
    if len(files) < 300 or not isinstance(count, int) or count <= 1 or depth >= 3:
        return [files]
    # Comparison pages mix side branches into the date order. Walk the
    # first parent of main instead. Two commits per merge is an estimate
    # for balancing the halves, never evidence that a diff is complete.
    owner, name = on_main.UPSTREAM.split('/')
    offset = max(1, count // 4)
    query = ('query { repository(owner: "%s", name: "%s") { object(expression: "%s~%d") { oid } } }'
             % (owner, name, end, offset))
    data = on_main.gh_json('graphql', fields=('-f', 'query=' + query))
    mid = data
    for field in ('data', 'repository', 'object', 'oid'):
        mid = mid.get(field) if isinstance(mid, dict) else None
    if not isinstance(mid, str) or not re.fullmatch('[0-9a-f]{40}', mid) or mid in (start, end):
        return None
    left = comparison_batches(start, mid, depth + 1)
    right = left and comparison_batches(mid, end, depth + 1)
    return left + right if left and right else None


def replay_listing(prior, folder, ref, revision, comparisons):
    """Rebuild a flat folder from a verified older listing and pinned compare results."""
    if not isinstance(prior, dict) or folder not in on_main.EXACT_FOLDERS:
        return None
    start = prior.get('revision')
    if 'revision' not in prior:  # Older folder caches used the pipeline's last full scan.
        try:
            previous = json.loads(CACHE.read_text())
            start = previous.get('commit') if isinstance(previous, dict) else None
        except (OSError, ValueError):
            return None
    if (start == revision or not all(isinstance(s, str) and re.fullmatch('[0-9a-f]{40}', s)
                                    for s in (start, revision))
            or verified_listing(prior, prior.get('sha')) is None
            or any(row['mode'] != '100644' for row in prior['tree'])):
        return None
    key = start, revision
    if key not in comparisons:
        comparisons[key] = comparison_batches(*key)
    if not comparisons[key]:
        return None
    prefix = folder + '/'
    rows = {item['path']: item for item in prior['tree']}
    for batch in comparisons[key]:
        # A rename may free a path that another change fills in this same diff.
        writes = {}
        for item in batch:
            if not isinstance(item, dict):
                return None
            path, kind = item.get('filename'), item.get('status')
            old = item.get('previous_filename') if kind == 'renamed' else path
            if (not isinstance(path, str) or not isinstance(old, str)
                    or kind not in ('added', 'modified', 'removed', 'renamed', 'copied')):
                return None
            if kind in ('removed', 'renamed') and old.startswith(prefix):
                rows.pop(old[len(prefix):], None)
            if kind != 'removed' and path.startswith(prefix):
                name = path[len(prefix):]
                writes[name] = dict(path=name, mode='100644', type='blob', sha=item.get('sha'))
        rows.update(writes)
    return dict(tree=[rows[k] for k in sorted(rows)], sha=ref, truncated=False, revision=revision)


def api_listing(base, ref, saved, revision=None, comparisons=None):
    # Keep one listing per large folder so a failure in a later folder
    # doesn't force another full download on the next scan.
    prior = None
    if saved:
        try:
            with gzip.open(saved, 'rt') as f:
                prior = json.load(f)
                listing = verified_listing(prior, ref)
            if listing is not None:
                return listing
        except (OSError, EOFError, ValueError, zlib.error):
            pass
    listing = local_listing(ref)
    if listing is not None:
        return listing
    if prior and revision:
        data = replay_listing(prior, saved.name.removesuffix('.json.gz'), ref, revision,
                              comparisons if comparisons is not None else {})
        listing = verified_listing(data, ref)
        if listing is not None:
            save_listing(saved, data)
            return listing
    data = on_main.gh_json(f'{base}/trees/{ref}', timeout=45)
    listing = verified_listing(data, ref)
    if saved and listing is not None:
        save_listing(saved, dict(data, revision=revision))
    return listing


def api_snapshot(cache=None):
    """Recover a full discovery snapshot when Git transport is unavailable."""
    base = f'repos/{on_main.UPSTREAM}/git'
    head = on_main.gh_json(f'{base}/ref/heads/main')
    obj = head.get('object') if isinstance(head, dict) else None
    revision = obj.get('sha') if isinstance(obj, dict) else None
    if not isinstance(revision, str) or not re.fullmatch('[0-9a-f]{40}', revision):
        return None

    # A shallow lint fetch may already contain the exact live commit even
    # when the filing checkout is behind and large tree API requests fail.
    for repo in (ROOT / '.oma/upstream-lint', REPO):
        pinned = on_main.reuse_live_git_tree(
            repo, SNAPSHOT, revision=revision)
        if pinned is not None:
            return revision, pinned[2]

    commit = on_main.gh_json(f'{base}/commits/{revision}')
    if not isinstance(commit, dict) or commit.get('sha') != revision:
        return None
    root = commit.get('tree')
    root_sha = root.get('sha') if isinstance(root, dict) else None
    if not isinstance(root_sha, str) or not re.fullmatch('[0-9a-f]{40}', root_sha):
        return None
    result = {}
    comparisons = {}

    def visit(ref, prefix, wanted):
        saved = None
        if cache is not None and prefix.rstrip('/') in on_main.EXACT_FOLDERS:
            saved = cache / (prefix.rstrip('/') + '.json.gz')
        listing = api_listing(base, ref, saved, revision, comparisons)
        if listing is None:
            return False
        children = {}
        for name, (kind, sha) in listing.items():
            path = prefix + name
            if wanted is not None and path not in wanted and not any(
                    w.startswith(path + '/') for w in wanted):
                continue
            if kind == 'tree':
                children[path] = sha
            elif kind == 'blob':
                result[path] = sha
        if not prefix and not set(on_main.EXACT_FOLDERS).issubset(children):
            return False
        return all(visit(sha, path + '/', None if wanted is None or path in wanted else wanted)
                   for path, sha in children.items())

    if not visit(root_sha, '', SNAPSHOT):
        return None
    print(f'Live discovery verified GitHub API trees at {revision}')
    return revision, result


def snapshot(live):
    if live:
        pinned = on_main.native_main_tree(SNAPSHOT, git_repo=REPO)
        if not pinned:
            recovered = api_snapshot(CACHE.parent / 'discovery-trees')
            if recovered is not None:
                return recovered
            raise SystemExit('Live tree unavailable. Run without --live to screen offline.')
        cache_native_listings(CACHE.parent / 'discovery-trees', pinned[2], pinned[0])
        return pinned[0], pinned[2]
    # Shallow clones can have unrelated histories. Rank the advertised
    # tracking refs by commit time for screening only, never for filing.
    lint = ROOT / '.oma/upstream-lint'
    options = []
    for repo, remote in ((REPO, 'upstream'), (lint, 'origin')):
        try:
            url = git('remote', 'get-url', remote, repo=repo)
            if url.removesuffix('.git') not in (
                    f'https://github.com/{on_main.UPSTREAM}',
                    f'git@github.com:{on_main.UPSTREAM}'):
                continue
            stamp, commit = git('log', '-1', '--format=%ct %H',
                                remote + '/main', repo=repo).split()
            options.append((int(stamp), repo, commit))
        except (OSError, subprocess.SubprocessError, ValueError):
            continue
    for _, repo, commit in sorted(options, key=lambda row: -row[0]):
        tree = on_main.snapshot_tree(repo, commit, SNAPSHOT)
        if tree is not None:
            return commit, tree
    raise SystemExit('Local upstream tree unavailable')


def one_open(directory, statements=None, claimed=None):
    seen = set()
    for path in sorted(directory.glob('one-open*.json'), key=lambda p: p.stat().st_mtime, reverse=True):
        payload = json.loads(path.read_text()).get('leads', {})
        for item in payload.get('items', []):
            root = item.get('problemId')
            if not root or root in seen:
                continue
            seen.add(root)
            leaves = item.get('leaves', [])
            if claimed is not None:
                claimed.update(f"proofs/{leaf['node']}.lean" for leaf in leaves if leaf.get('claim') and leaf.get('node'))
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


def pinned_routes(tree, directory):
    """Screen standard H1 → ... → Hk reductions, using only matching Git blobs."""
    branches = {}
    goals = {}
    solved = {p[7:-5] for p in tree if p.startswith('proofs/') and PATH.fullmatch(p)}
    for path, sha in tree.items():
        match = re.fullmatch(r'reductions/(.+)\.R\d{1,2}\.lean', path)
        if not match or not PATH.fullmatch(path):
            continue
        try:
            raw = (directory / path).read_bytes()
        except OSError:
            continue
        if on_main.blob_id(raw) != sha:
            continue
        # Require the declared obligations and the final implication to agree.
        # Leave other formats to the wiki. These are leads, never filing evidence.
        text = raw.decode('utf-8', errors='replace')
        # Nested reductions can name the parent hypothesis directly.
        main = re.findall(
            r'(?m)^theorem\s+main\s*:\s*((?:H\d+\s*→\s*)+)'
            r'(?:type_of%|(OMA\.R_[\w\']+\.H\d+)\s*:=)', text)
        if len(main) != 1:
            continue
        hypotheses, target = main[0]
        if target:
            parent = re.fullmatch(r'(.+\.R\d+)\.(H\d+)', match[1])
            if not parent or target != 'OMA.R_' + re.sub(r'[-.]', '_', parent[1]) + '.' + parent[2]:
                continue
        defs = list(re.finditer(r'(?m)^def\s+H(\d+)\s*:\s*Prop\s*:=', text))
        # Copied helper reductions can have their own H1, H2, etc. Only
        # disambiguate when the file's namespace is explicitly delimited.
        # It may be reopened for main after the helper proofs.
        if len(defs) > hypotheses.count('→'):
            namespace = re.escape('OMA.R_' + re.sub(r'[-.]', '_', path[11:-5]))
            markers = list(re.finditer(
                rf'(?m)^(namespace|end)[ \t]+{namespace}[ \t]*$', text))
            if not markers or len(markers) % 2 or any(
                    m[1] != ('namespace' if i % 2 == 0 else 'end')
                    for i, m in enumerate(markers)):
                continue
            spans = [(a.end(), b.start()) for a, b in zip(markers[::2], markers[1::2])]
            mains = list(re.finditer(r'(?m)^theorem\s+main\s*:', text))
            if len(mains) != 1 or not any(a < mains[0].start() < b for a, b in spans):
                continue
            defs = [m for m in defs if any(a < m.start() < b for a, b in spans)]
        # Some reductions define H2 before referring to it in H1. Only the
        # implication needs canonical order. Keep the exact multiplicities.
        numbers = sorted(m[1] for m in defs)
        if (not 2 <= len(defs) <= 4 or
                numbers != list('1234'[:len(defs)]) or numbers != re.findall(r'H(\d+)', hypotheses)):
            continue
        children = []
        for m in defs:
            child = path[11:-5] + '.H' + m[1]
            children.append(child)
            goal = re.split(r'\n(?:\s*\n|/|def |theorem |lemma |end |namespace |--)', text[m.end():].strip(), maxsplit=1)[0]
            goals[child] = (path, goal)
        branches.setdefault(match[1], []).append(children)

    return branches, goals, solved


def pending_routes(tree, directory, targets, found):
    """Report competing PRs only when one pinned route has every child covered."""
    roots = {re.split(r'\.R\d+\.H\d+', path[7:-5], maxsplit=1)[0] for path in targets}
    relevant = {p: sha for p, sha in tree.items()
                if re.split(r'\.R\d+\.', p.partition('/')[2], maxsplit=1)[0].removesuffix('.lean') in roots}
    branches, _, solved = pinned_routes(relevant, directory)
    coverage = {node: set() for node in solved}
    for path, number in found.items():
        if number and path.startswith('proofs/') and PATH.fullmatch(path):
            coverage.setdefault(path[7:-5], {number})
    pending = {}
    for node in sorted(branches, key=len, reverse=True):
        options = [set().union(*(coverage[c] for c in children))
                   for children in branches[node] if all(c in coverage for c in children)]
        if node in coverage:
            options.append(coverage[node])
        if options:
            coverage[node] = min(options, key=len)
            if coverage[node]:
                pending[f'proofs/{node}.lean'] = sorted(coverage[node])
    return pending


def local_routes(tree, directory, statements, skip, completed, closing=None):
    branches, goals, solved = pinned_routes(tree, directory)
    # Deeper steps are processed first. Any complete alternative solves its parent.
    for node in sorted(branches, key=len, reverse=True):
        if any(all(c in solved for c in children) for children in branches[node]):
            solved.add(node)
    completed.update(f'proofs/{node}.lean' for node in solved if node in branches)

    def visit(node):
        if node in solved:
            return
        for children in branches.get(node, []):
            left = [c for c in children if c not in solved]
            if len(left) == 1:
                child = left[0]
                parent, goal = goals[child]
                target = f'proofs/{child}.lean'
                if not PATH.fullmatch(target):
                    continue
                # A claim on this step competes with each enclosing solution,
                # even if the step itself was excluded from the shortlist.
                if closing is not None:
                    for ancestor in on_main.proof_ancestors(target):
                        closing.setdefault(ancestor, set()).add(target)
                if target not in skip:
                    statements[target] = goal
                    yield target, parent, False, len(goal)
                yield from visit(child)

    for node in branches:
        if not re.search(r'\.R\d+\.H\d+$', node):
            yield from visit(node)


def statement_corrections(tree, cache, *, revision=None):
    """Map old proof roots to their newest confirmed edition in this snapshot."""
    # Mirror lib/corrections.ts and scripts/build_statements.mjs. A normal
    # problem may itself end in -c2, so the first line is essential.
    candidates = {}
    for path in tree:
        if not path.startswith('statements/') or not PATH.fullmatch(path):
            continue
        match = re.fullmatch(r'statements/(.+)-c([2-9]|[1-9][0-9])\.lean', path)
        if not match:
            continue
        base, number = match[1], int(match[2])
        parent = base if number == 2 else f'{base}-c{number - 1}'
        if f'statements/{parent}.lean' in tree:
            candidates[path.replace('statements/', 'proofs/')] = parent
    if not candidates:
        return {}
    sources = discovery.sources(tree, candidates, cache, revision is not None, revision=revision)
    if missing := candidates.keys() - sources.keys():
        print('Unverified statement editions. Check before picking either version:', *sorted(missing))
    children = {}
    for path, source in sources.items():
        parent = candidates[path]
        if source.partition('\n')[0].removesuffix('\r') == f'-- corrects: {parent}':
            children[f'proofs/{parent}.lean'] = path
    # An edition may itself have a correction. Only follow verified links.
    newest = {}
    for parent, path in children.items():
        while path in children:
            path = children[path]
        newest[parent] = path
    return newest


def uncertain_assignments(directory):
    """Keep ambiguous desk writes out of new handouts, even without the local timer log."""
    paths = set()
    for log in directory.glob('*-desk.tsv'):
        with log.open(encoding='utf-8', newline='') as stream:
            rows = csv.DictReader(stream, delimiter='\t')
            if rows.fieldnames != ['utc', 'target', 'kind', 'http', 'result', 'cf_ray']:
                continue
            for row in rows:
                # The desk can also return an explicit steps_paused refusal with HTTP 503.
                if row['http'] == '503' and row['result'] == '1102':
                    path = f"proofs/{row['target']}.lean"
                    if PATH.fullmatch(path):
                        paths.add(path)
    return paths


def excluded(text):
    """Recognize common first-column IDs, without matching incidental references in notes."""
    paths = set()
    text = re.sub(r'^- (?:\d{4}-\d\d-\d\d, |\*\*)([^\n]+)', r'| \1 |', text, flags=re.MULTILINE)
    for cell in re.findall(r'^\|\s*([^|\n]+)\|', text, re.MULTILINE):
        paths.update(re.findall(r"\((proofs/[\w.'-]+\.lean)\)", cell))
        # Follow only an initial list of IDs separated by commas or “and”.
        # Text after a description starts can refer to unrelated problems.
        rest = cell.strip()
        # Catalog paths preserve case. Require a complete leaf suffix so a
        # linked title or a reduction label never hides the entire problem.
        catalog = re.match(
            r"^[`*\[]*([A-Z][\w']*(?:\.[\w']+)+?)[ .]+((?:R\d+\.H\d+\.)*R\d+\.H\d+)"
            r"(?=$|[\s\]`*,]|\.(?:\s|$))", rest)
        if catalog and not re.fullmatch(r'(?:A|MO|MSE)\d+', catalog[1].split('.')[0]):
            path = f'proofs/{catalog[1]}.{catalog[2]}.lean'
            if PATH.fullmatch(path):
                paths.add(path)
                continue
        while match := re.match(
                r'^[`*\[]*((?:M(?:O|SE)[ -]?\d+|(?:oeis-)?A\d+|arxiv[ -]\d{4}\.\d{4,5})'
                r'(?:-c[0-9]+)*)\b(?:[ .]+(R\d+(?:\.H\d+\.R\d+)*\.H\d+))?',
                rest, re.IGNORECASE):
            if match[1].lower().startswith(('mse', 'arxiv')) and re.match(r'[ .]+R\d+\b', rest[match.end():], re.I):
                break
            name = re.sub(r'^(mo|mse)[ -]?', r'\1-', match[1].lower())
            name = re.sub(r'^arxiv ', 'arxiv-', name)
            name = re.sub(r'^a(?=\d)', 'oeis-a', name)
            paths.add(f"proofs/{name}{'.' + match[2].upper() if match[2] else ''}.lean")
            tail = rest[match.end():].lstrip('`* ')
            separator = re.match(r'(?:,\s*(?:and\s+)?|and\s+)', tail)
            if not separator:
                break
            rest = tail[separator.end():]
    return paths


def matching_closures(ranked, routes, statements, pattern):
    """Match only pinned local hypotheses, preserving rank and excluding wiki-only rows."""
    local = {row[0] for row in routes}
    return [path for path in ranked if path in local
            and pattern.search(' '.join(statements[path].split()))]


def fresh_roots_first(roots, tracked):
    """Keep the mixed order, but revisit trees with pending filings last."""
    underway = {ancestor for path in tracked for ancestor in on_main.proof_ancestors(path)}
    return sorted(roots, key=underway.__contains__)


def rank(tree, recent, leaves, skip, settled=frozenset(), *, unreduced=False):
    reduced = {re.sub(r'\.R\d+\.lean$', '.lean', path.replace('reductions/', 'statements/'))
               for path in tree if path.startswith('reductions/')}
    roots, closures = {}, {}
    for path in tree:
        if not path.startswith('statements/') or not PATH.fullmatch(path):
            continue
        target = path.replace('statements/', 'proofs/')
        if target in tree or target in skip or target in settled or (unreduced and path in reduced):
            continue
        familiar = path.startswith(('statements/mo-', 'statements/oeis-'))
        roots[target] = (path not in recent, not familiar, path in reduced, recent.get(path, 0), target)
    for target, parent, ready, length in leaves:
        if (parent not in tree or target in tree or target in skip or target in roots
                or target in settled or any(p in tree or p in settled for p in on_main.proof_ancestors(target))):
            continue
        familiar = target.startswith(('proofs/mo-', 'proofs/oeis-'))
        closures[target] = (not familiar, not ready, parent not in recent, length or 10**9, target)
    return [[p for p in sorted(group, key=group.get)] for group in (roots, closures)]


def changed_input_lines(changed, tree, limit):
    """Report direct proof coverage without spending open input slots on it."""
    uncovered, covered = [], []
    for path in changed:
        proofs = ([path.replace('statements/', 'proofs/', 1)] if path.startswith('statements/')
                  else on_main.proof_ancestors(path))
        proof = next((p for p in proofs if p in tree), None)
        if proof:
            covered.append(f'COVERED {path} by {proof}')
        else:
            uncovered.append(f'INPUT {path}')
    return uncovered[:limit] + covered[:limit]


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


def archive_reviews(root, tracked, tree):
    """Report untracked local paths with a visible parent and no enclosing proof."""
    from watch_submission import strip_lean

    for folder in ('proofs', 'reductions'):
        for file in sorted((root / folder).glob('*.lean')):
            path = file.relative_to(root).as_posix()
            if not PATH.fullmatch(path) or path in tracked or path in tree:
                continue
            if any(p in tree for p in on_main.proof_ancestors(path)):
                continue
            node = re.sub(r'\.R\d+$', '', file.stem) if folder == 'reductions' else file.stem
            step = re.fullmatch(r'(.+\.R\d+)\.(H\d+)', node)
            parent = f'reductions/{step[1]}.lean' if step else f'statements/{node}.lean'
            if parent not in tree:
                continue
            label = 'REVIEW'
            if step:
                try:
                    raw = (root / '.oma/upstream-lint' / parent).read_bytes()
                except OSError:
                    raw = None
                if raw is None or on_main.blob_id(raw) != tree[parent]:
                    label = 'UNKNOWN parent source missing or stale'
                elif f'def{step[2]}:Prop:=' not in strip_lean(raw.decode()):
                    label = f'UNKNOWN no standard {step[2]} declaration'
            yield f'{label} {path} (parent {parent} {tree[parent]})'


def filing_reviews(records, tree, corrections=None):
    """Keep actionable landings visible until reconciled, even on unchanged scans."""
    for path, row in records.items():
        if path in tree:
            if state(path, tree, {}).startswith('same bytes on main '):
                yield f'REVIEW matching file on main {path} {tree[path]} — verify merge and archive'
            continue
        if corrections:
            root = next((p for p in (path, *on_main.proof_ancestors(path)) if p in corrections), None)
            if root:
                pr = f" PR #{row['pr']}" if row.get('pr') else ''
                yield (f'REVIEW{pr} {path} keeps its original target. '
                       f'Check the corrected statement separately for {corrections[root]}')
                continue
        if row.get('stage') != 'checked' or row.get('competition') in ('rival', 'covered'):
            continue
        if any(ancestor in tree for ancestor in on_main.proof_ancestors(path)):
            continue
        # Older records describe the prerequisite in prose. The step name
        # identifies the parent even when its receipt is the only link.
        step = re.fullmatch(r'proofs/(.+[.]R[0-9]+)[.]H[0-9]+[.]lean', path)
        if not step:
            step = re.fullmatch(r'reductions/(.+[.]R[0-9]+)[.]H[0-9]+[.]R[0-9]+[.]lean', path)
        if not step:
            continue
        parent = f'reductions/{step[1]}.lean'
        if parent in tree and (parent in records or row.get('prerequisite') == parent):
            yield (f'REVIEW landed prerequisite {parent} {tree[parent]} for {path} — '
                   'verify bytes, checker and competition before filing')


def statement_only_prs(prs):
    """Identify exact single-statement diffs mislabelled as proofs by the site feed."""
    numbers = sorted({n for n in prs.values() if type(n) is int and n > 0})
    if not numbers:
        return set()
    fields = ''.join(
        f'p{n}:pullRequest(number:{n}){{number state baseRefName changedFiles '
        'files(first:1){totalCount nodes{path}}}' for n in numbers)
    query = '{repository(owner:"lefttosolve2",name:"open-math-agents"){' + fields + '}}'
    result = on_main.gh_json('graphql', fields=('-f', 'query=' + query),
                             timeout=5, label='ENCLOSING')
    try:
        if not result or result.get('errors'):
            return set()
        rows = result['data']['repository']
        return {path for path, number in prs.items() if number and
                rows.get(f'p{number}') == {
                    'number': number, 'state': 'OPEN', 'baseRefName': 'main', 'changedFiles': 1,
                    'files': {'totalCount': 1, 'nodes': [
                        {'path': path.replace('proofs/', 'statements/', 1)}]}}}
    except (AttributeError, KeyError, TypeError):
        return set()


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
        statements = statement_only_prs(prs)
        for parent, number in prs.items():
            if parent in statements:
                print(f'Statement-only PR #{number} reported for {parent}. Recheck proof paths before filing.')
            elif number:
                print(f'REVIEW enclosing PR #{number} on {parent} affects', *descendants[parent])


def matching_roots(roots, tree, pattern, cache):
    """Filter already-ranked roots on pinned local statements before querying queues."""
    sources = discovery.sources(tree, roots, cache, live=False)
    matches = []
    parsed = 0
    for path in roots:
        text = sources.get(path, '')
        declaration = re.search(r'(?ms)^theorem\s+main\b(.*?)\s*:=\s*by\b', text)
        if declaration:
            parsed += 1
            if pattern.search(' '.join(declaration[1].split())):
                matches.append(path)
    print(f'Root pattern: {len(matches)} matches among {parsed} local declarations, '
          f'{len(roots) - parsed} missing, stale or unrecognized')
    return matches


def input_priority(changed, cached):
    """History only affects ordering. Snapshot and competition errors stay visible."""
    try:
        # Limit commits before filtering. A pathspec makes Git walk arbitrarily
        # far back for 100 matching commits on proof-heavy branches.
        history = git('log', '--min-parents=1', '-100', '--format=', '--name-status',
                      '--no-renames', '--first-parent', '--diff-merges=first-parent',
                      'upstream/main').splitlines()
        recent = [row[2:] for row in history
                  if row.startswith(('A\tstatements/', 'A\treductions/'))]
    except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
        print(f'Local history unavailable ({type(error).__name__}). Ranking by changes and cached paths.',
              flush=True)
        recent = []
    return list(dict.fromkeys([*changed, *cached, *recent]))[:5000]


def scan(args):
    previous = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    commit, tree = snapshot(args.live)
    print('Live' if args.live else 'Local', commit, '— screening only. Check PRs, desk and all six screens.')
    plan = ledger.plan(ROOT / 'PLAN.md')
    records = ledger.read(ROOT)
    tracked = sorted(set(inventory(plan)) | set(records))
    if getattr(args, 'archive', False):
        rows = list(archive_reviews(ROOT, set(tracked), tree))
        print(f'Archive review: {len(rows)} to inspect')
        for row in rows:
            print(row)
        return
    corrections = statement_corrections(tree, CACHE.parent / 'statements',
                                        revision=commit if args.live else None)
    if args.live:
        for review in filing_reviews(records, tree, corrections):
            print(review, flush=True)
    paths = {p: sha for p, sha in tree.items() if p.startswith(('statements/', 'reductions/'))}
    baseline = previous.get('inputs')
    if baseline is None and args.live:
        baseline = on_main.snapshot_tree(REPO, git('rev-parse', 'upstream/main'), ('statements', 'reductions'))
    changed = []
    if args.live and baseline is not None:
        changed = sorted((p for p in paths if paths[p] != baseline.get(p)),
                         key=lambda p: (not p.startswith('statements/'), p))
    priority = input_priority(changed, previous.get('recent', []))
    skip = set(tracked) | filing.recorded_paths(ROOT / 'SINGLES.md')
    skip.update(pace.receipts(ROOT / '.oma/site-receipts.tsv', 0))
    prior = (ROOT / 'CANDIDATES-dropped.md').read_text() + '\n' + status.section(plan, 'Parked') + '\n' + status.section(plan, 'Skipped')
    skip.update(excluded(prior))
    skip.update(re.findall(r'\bTimer: ([^\s]+)', plan))
    active = (ROOT / 'LEADS-ACTIVE.md').read_text()
    skip.update(excluded(active))
    skip.update(excluded((ROOT / 'CANDIDATES.md').read_text()))
    skip.update(pace.exclusions(pace.read(pace.JOURNAL), int(time.time())))
    skip.update(uncertain_assignments(ROOT / 'reviews'))
    if args.live and not args.unreduced:
        wiki = wiki_leads.read_leads(wiki_leads.CACHE_DIRECTORY, 'one-open')
        print('Wiki first page', wiki['source'], wiki.get('observed_utc', ''), 'other pages cached')
    statements = {}
    wiki_rows = [] if args.unreduced else list(one_open(wiki_leads.CACHE_DIRECTORY, statements, skip))
    leaves = wiki_rows
    closing = {}
    if args.local_routes:
        completed = set()
        extra = list(local_routes(tree, ROOT / '.oma/upstream-lint', statements, skip, completed, closing))
        skip.update(completed)
        print('Local routes:', len(extra), 'candidate steps before deduplication and competition checks')
        leaves = extra + [row for row in wiki_rows
                          if not any(p in completed for p in on_main.proof_ancestors(row[0]))]
    settled, paused = lead_exclusions(tree, ROOT / '.oma/upstream-lint', revision=commit if args.live else None)
    print('Known or settled IDs in pinned local records:', len(settled))
    print('Desk stops for new assignments:', len(paused))
    if corrections:
        print('Superseded statements excluded from new leads:', len(corrections))
    groups = rank(tree, {p: i for i, p in enumerate(priority)}, leaves,
                  skip, settled | paused | corrections.keys(), unreduced=args.unreduced)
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
    groups[0] = fresh_roots_first(interleave(mix(new), mix(old)), tracked)
    if args.catalog_pattern is not None:
        catalog = catalog_roots(tree, args.catalog_pattern, skip | settled | paused | corrections.keys())
        statements.update(catalog)
        groups = [sorted(catalog, key=lambda p: len(catalog[p])), []]
        print('Matching open catalog roots without reductions:', len(catalog))
    elif args.root_pattern is not None:
        groups[0] = matching_roots(groups[0], tree, args.root_pattern, CACHE.parent / 'statements')
        groups[1] = []
    elif args.closure_pattern is not None:
        groups = [[], matching_closures(groups[1], extra, statements, args.closure_pattern)]
        print('Matching local closures:', len(groups[1]))
    observed = int(time.time())
    answers = queue(tracked) if args.live else {}
    if args.live:
        review_enclosing_prs(tracked, tree)
    leads, blocks = shortlist(groups, statements, tree, args, previous, observed, closing, revision=commit)
    states = {p: state(p, tree, answers) for p in tracked}
    print('Inventory', len(states), 'tracked. Queue absence alone never confirms a merge.')
    for path, value in states.items():
        if args.all or not args.live or previous.get('states', {}).get(path) != value:
            print(path, value)
    if args.live:
        print(len(changed), 'new or changed inputs since baseline')
        discovery.pr_times(ROOT)
        for line in changed_input_lines(changed, tree, args.limit):
            print(line)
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


def competition_checks(target, tree, recent, closing):
    """Include activity on verified one-step routes, without claiming a merge."""
    paths = discovery.competition_paths(target, tree, recent)
    for leaf in sorted(closing.get(target, ())):
        paths.extend(discovery.competition_paths(leaf, tree, recent))
    return list(dict.fromkeys(paths))


def shortlist(groups, statements, tree, args, previous, observed, closing=None, *, revision=None):
    closing = closing or {}
    live = args.live
    recent = discovery.recent_files() if live else None
    blocks = {p: item for p, item in previous.get('blocks', {}).items() if item['until'] > observed}
    if getattr(args, 'window', False):
        # Slice before filtering so expiring holds do not shift page boundaries.
        pages = [[p for p in group[args.offset:args.offset + args.limit] if p not in blocks]
                 for group in groups]
    else:
        pages = [[p for p in group if p not in blocks][args.offset:] for group in groups]
    index = discovery.proof_index(ROOT)
    candidates = [[], []]
    width = max(30, args.limit * 3)
    for page in range(args.pages if live else 1):
        selections = [g[page*width:(page+1)*width] if sum(r['screen'] == 'screen' for r in rows) < args.limit else []
                      for g, rows in zip(pages, candidates, strict=True)]
        checks = {p: competition_checks(p, tree, recent, closing) for group in selections for p in group}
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
                statements.update(discovery.sources(tree, wanted, CACHE.parent / 'statements', live, revision=revision))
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
    if live and getattr(args, 'search_prs', False):
        # Search the strongest leads first and bound the extra API work.
        # A stale site feed can leave every lead unknown. GitHub can
        # still identify competitors, but cannot clear missing site checks.
        targets = []
        for label in ('screen', 'unknown'):
            ranked = [sorted((r for r in rows if r['screen'] == label),
                             key=lambda r: -r['score']) for rows in candidates]
            targets.extend(r['path'] for r in interleave(*ranked)[:30 - len(targets)])
            if len(targets) == 30:
                break
        found, complete = discovery.search_files(targets)
        found, complete = discovery.check_batch_map(targets, found, complete, CACHE.parent / 'batch-map')
        pending = pending_routes(tree, ROOT / '.oma/upstream-lint', targets, found)
        print(f'Older PR search: {len(complete)}/{len(targets)} complete. Unchecked leads are UNKNOWN.')
        for rows in candidates:
            kept = []
            for row in rows:
                path = row['path']
                paths = competition_checks(path, tree, found, closing)
                if label := discovery.competition_reason(path, {}, {}, found, paths):
                    blocks[path] = {'reason': label, 'until': observed + 7200}
                    continue
                covered = next((p for p in (path, *on_main.proof_ancestors(path)) if p in pending), None)
                if covered:
                    numbers = ', '.join(f'#{n}' for n in pending[covered])
                    blocks[path] = {'reason': f'Pending route for {covered} via PRs {numbers}',
                                    'until': observed + 7200}
                    continue
                if path not in complete:
                    row['screen'] = 'unknown'
                kept.append(row)
            rows[:] = kept
    for rows in candidates:
        rows.sort(key=lambda row: (order[row['screen']], -row['score']))
        leads.extend(rows[:args.limit])
    print('Blocked paths cached:', len(blocks), 'SCREEN requires all six checks. UNKNOWN needs live evidence.')
    return leads, blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', action='store_true', help='refresh upstream tree, wiki and earliest receipts')
    parser.add_argument('--archive', action='store_true',
                        help='only inspect local files outside the filing inventory against the selected tree')
    parser.add_argument('--local-routes', action='store_true',
                        help='also trace one-step closures through cached upstream reductions')
    patterns = parser.add_mutually_exclusive_group()
    patterns.add_argument('--closure-pattern', metavar='REGEX',
                          help='only screen matching local hypotheses on one-step routes')
    patterns.add_argument('--catalog-pattern', metavar='REGEX',
                        help='screen open Formal Conjectures declarations without reductions')
    patterns.add_argument('--root-pattern', metavar='REGEX',
                        help='only screen locally verified root declarations matching this regex')
    parser.add_argument('--unreduced', action='store_true',
                        help='only screen statement roots without a merged reduction, optionally with --root-pattern')
    parser.add_argument('--search-prs', action='store_true',
                        help="also check GitHub's search index and the merger's batch file map for up to 30 live leads")
    parser.add_argument('--all', action='store_true', help='include unchanged pending states')
    parser.add_argument('--limit', type=int, default=10)
    parser.add_argument('--pages', type=int, default=3, help='maximum candidate pages per live scan')
    parser.add_argument('--window', action='store_true',
                        help='inspect only the next --limit positions per lane from --offset, before holds')
    parser.add_argument('--offset', type=int, default=0)
    args = parser.parse_args()
    if args.unreduced and (args.closure_pattern is not None or args.catalog_pattern is not None or args.local_routes):
        parser.error('--unreduced selects statement roots only, incompatible with closures or catalog mode')
    if args.closure_pattern is not None:
        args.local_routes = True
        try:
            args.closure_pattern = re.compile(args.closure_pattern)
        except re.error as exc:
            parser.error(f'invalid closure pattern: {exc}')
    if args.catalog_pattern is not None:
        try:
            args.catalog_pattern = re.compile(args.catalog_pattern)
        except re.error as exc:
            parser.error(f'invalid catalog pattern: {exc}')
    if args.search_prs and not args.live:
        parser.error('--search-prs requires --live')
    if args.root_pattern is not None:
        try:
            args.root_pattern = re.compile(args.root_pattern)
        except re.error as exc:
            parser.error(f'invalid root pattern: {exc}')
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
