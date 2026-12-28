#!/usr/bin/env python3
"""Compare every file we have filed with upstream main, using one pinned upstream tree.

  python3 scripts/on_main.py            # what to close, what landed, what to refile as a shorter replacement
  python3 scripts/on_main.py proofs/mo-123456.lean reductions/x.R1.lean   # only these paths: use it before filing
  python3 scripts/on_main.py --batch    # also list the receipted files to send in the next "[batch]" pull request
  python3 scripts/on_main.py --ancestors --fallback proofs/mo-123456.R1.H1.lean
  python3 scripts/on_main.py --git-head PATH ...  # live Git tree audit, without REST
  python3 scripts/on_main.py --git-head --save-blobs DIR PATH ...  # keep hash-verified input files
  python3 scripts/on_main.py --git-head --save-blobs DIR --checker-files PATH ...
  python3 scripts/on_main.py --snapshot FULL_COMMIT [PATH ...]  # offline screening from the adjacent clone

Once a proof is on main, a replacement must preserve its credit and source lines and save
at least 5% and 20 counted characters. This script estimates length. Check both length and
headers with the pinned tools/prooflen.py before filing an authorized replacement. It can
earn the shortest-proof record. The original solver keeps first-solve credit.

The full status scan asks GitHub about each pull request and often times out under load. This reads the relevant paths or directory
listings at the same commit. Use a recorded commit with --snapshot during an outage.

Exit status: 0 nothing to do; 3 there are lines to act on; 1 upstream main could not be read.
"""
import argparse
import base64
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from urllib.parse import quote

import inventory as ledger
from status import SCAN_COOLDOWN, queue_cooldown
from watch_submission import (GITHUB_THROTTLE_SECONDS, github_throttling,
                              github_timeout_output, record_throttle)

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = 'lefttosolve2/open-math-agents'
SITE = 'https://lefttosolve.com'
FOLDERS = ('proofs', 'reductions')
EXACT_FOLDERS = (*FOLDERS, 'statements')
CHECKER_FILES = (
    'data/catalog.json', 'tools/check.sh', 'tools/lint.py', 'tools/large_proofs.txt',
    'tools/oma_audit.lean', 'tools/oma_guard.lean', 'tools/oma_stage.lean', 'tools/proof_checkout.py',
)
NOT_FOUND = object()


def bounded_read(args, timeout=15, *, input=None):
    try:
        result = subprocess.run(args, input=input, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    return result.stdout if result.returncode == 0 else None


def gh_json(path, timeout=15, *, allow_missing=False, fields=(), label="ON MAIN"):
    if cooldown := queue_cooldown(include_scan_failure=False):
        print(f'{label}: {path} deferred ({cooldown})', file=sys.stderr)
        return None
    try:
        result = subprocess.run(['gh', 'api', '--include', path, *fields], capture_output=True,
                                text=True, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        result = None
        stdout = github_timeout_output(error.stdout)
        stderr = github_timeout_output(error.stderr)
    else:
        stdout, stderr = result.stdout, result.stderr
    parts = re.split(r'\r?\n\r?\n', stdout, maxsplit=1)
    headers = parts[0] if parts[0].startswith('HTTP/') else ''
    body = parts[-1] if len(parts) == 2 or not headers else ''
    wait, limited = github_throttling(headers + '\n' + stderr +
                                      ('\n' + body if result is not None and result.returncode else ''))
    if wait or limited:
        record_throttle(SCAN_COOLDOWN, max(wait, GITHUB_THROTTLE_SECONDS if limited else 0))
    if result is None:
        reason = f'timed out after {timeout}s'
    elif allow_missing and not (wait or limited) and re.match(r'^HTTP/\S+ 404\b', headers):
        return NOT_FOUND
    elif not (wait or limited) and (result.returncode == 0 or
                                    path == 'graphql' and re.match(r'^HTTP/\S+ 200\b', headers)):
        try:
            return json.loads(body)
        except ValueError:
            reason = 'unreadable JSON'
    else:
        reason = f'gh exit {result.returncode}'
    diagnostics = [line for line in headers.splitlines() if re.match(
        r'^(?:HTTP/|retry-after:|x-ratelimit-(?:remaining|reset):|x-github-request-id:)',
        line, re.I)]
    if cooldown := queue_cooldown(include_scan_failure=False):
        diagnostics.append(cooldown)
    print(f'{label}: {path} ({", ".join([reason, *diagnostics])})', file=sys.stderr)
    return None


def native_blobs(repo, hashes):
    requested = sorted(set(hashes))
    if not requested:
        return {}
    git = ['git', '--no-lazy-fetch', '-C', str(repo)]
    sources = ('\n'.join(requested) + '\n').encode('ascii')
    if bounded_read(git + ['-c', 'fetch.negotiationAlgorithm=noop', 'fetch', '--quiet',
                           '--no-tags', '--no-write-fetch-head', '--filter=blob:none',
                           f'https://github.com/{UPSTREAM}.git', '--stdin'],
                    timeout=25, input=sources) is None:
        print('ON MAIN: native Git blob fetch failed or exceeded 25 seconds', file=sys.stderr)
        return None
    data = {}
    for sha in requested:
        raw = bounded_read(git + ['cat-file', 'blob', sha])
        if raw is None or blob_id(raw) != sha:
            print(f'ON MAIN: could not verify native Git blob {sha}', file=sys.stderr)
            return None
        data[sha] = raw
    return data


def pinned_raw_blobs(revision, tree, *, partial=False):
    """Recover bytes from raw GitHub using the already verified Git tree."""
    deadline = monotonic() + 15
    data = {}
    for path, sha in tree.items():
        if sha in data:
            continue
        remaining = deadline - monotonic()
        if remaining <= 0:
            if partial:
                break
            print('ON MAIN: pinned raw read exceeded the 15-second bundle deadline', file=sys.stderr)
            return None
        url = f'https://raw.githubusercontent.com/{UPSTREAM}/{revision}/{quote(path)}'
        raw = bounded_read(['curl', '--fail', '--silent', '--show-error', url],
                           timeout=min(5, remaining))
        if raw is None or blob_id(raw) != sha:
            if partial:
                continue
            print(f'ON MAIN: pinned raw read could not verify {path} at {revision}', file=sys.stderr)
            return None
        data[sha] = raw
    return data


def save_native_snapshot(destination, revision, tree_sha, paths, tree, blobs):
    destination.mkdir(parents=True)
    for path, sha in tree.items():
        target = destination / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(blobs[sha])
    manifest = dict(commit=revision, tree=tree_sha, paths={path: tree.get(path) for path in paths})
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n', encoding='utf-8')


def advertised_main_revision():
    remote = bounded_read(['git', 'ls-remote', '--exit-code',
                           f'https://github.com/{UPSTREAM}.git', 'refs/heads/main'],
                          timeout=10)
    match = re.fullmatch(rb'([0-9a-f]{40})\trefs/heads/main\n?', remote or b'')
    return match[1].decode('ascii') if match else None


def reuse_live_git_tree(repo, paths, *, blob_cache=None, revision=None):
    """Reuse local objects at a revision verified against the live branch head."""
    if not repo.is_dir():
        return None
    if revision is None:
        revision = advertised_main_revision()
        if revision is None:
            return None
    git = ['git', '--no-lazy-fetch', '-C', str(repo)]
    root = bounded_read(git + ['rev-parse', '--verify', f'{revision}^{{tree}}'])
    tree_sha = (root or b'').strip()
    if not re.fullmatch(rb'[0-9a-f]{40}', tree_sha):
        return None
    tree = snapshot_tree(repo, revision, paths)
    if tree is None:
        return None
    if blob_cache is not None:
        blobs = {}
        for sha in set(tree.values()):
            raw = bounded_read(git + ['cat-file', 'blob', sha])
            if raw is None or blob_id(raw) != sha:
                blobs = pinned_raw_blobs(revision, tree)
                if blobs is None:
                    return None
                break
            blobs[sha] = raw
        blob_cache.update(blobs)
    print(f'ON MAIN: native Git verified upstream main at {revision} using local objects')
    return revision, tree_sha.decode('ascii'), tree


def native_main_tree(paths, *, blob_cache=None, git_repo=None):
    """Read one live tree without changing refs in the filing checkout."""
    if git_repo is not None:
        local = reuse_live_git_tree(git_repo, paths, blob_cache=blob_cache)
        if local is not None:
            return local
    with TemporaryDirectory(prefix='on-main-') as repo:
        git = ['git', '-C', repo]
        if bounded_read(git + ['init', '--quiet', '--bare']) is None:
            return None
        # Large upstream trees can take 35–45s even without blobs. Avoid an early API fallback.
        fetch_timeout = 75
        if bounded_read(git + ['-c', 'protocol.version=2', 'fetch', '--quiet', '--no-tags',
                               '--depth=1', '--filter=blob:none',
                               f'https://github.com/{UPSTREAM}.git', 'refs/heads/main'],
                        timeout=fetch_timeout) is None:
            print(f'ON MAIN: native Git fetch failed or exceeded {fetch_timeout} seconds', file=sys.stderr)
            return None
        refs = bounded_read(git + ['rev-parse', 'FETCH_HEAD^{commit}', 'FETCH_HEAD^{tree}'])
        hashes = (refs or b'').split()
        if len(hashes) != 2 or any(not re.fullmatch(rb'[0-9a-f]{40}', sha) for sha in hashes):
            return None
        revision, tree_sha = (sha.decode('ascii') for sha in hashes)
        tree = snapshot_tree(repo, revision, paths)
        if tree is not None and blob_cache is not None:
            blobs = native_blobs(repo, tree.values())
            if blobs is None:
                blobs = pinned_raw_blobs(revision, tree)
                if blobs is None:
                    return None
            blob_cache.update(blobs)
    if tree is not None:
        print(f'ON MAIN: native Git verified upstream main at {revision}')
        return revision, tree_sha, tree
    return None


def main_tree(folders=FOLDERS, *, git_repo=None, paths=()):
    """Read both folders at one verified upstream commit."""
    head = gh_json(f'repos/{UPSTREAM}/git/ref/heads/main')
    revision = head.get('object', {}).get('sha') if isinstance(head, dict) else None
    if not revision:
        return None
    if git_repo is not None and isinstance(revision, str) and re.fullmatch(r'[0-9a-f]{40}', revision):
        local = snapshot_tree(git_repo, revision, folders)
        if local is not None:
            return local
    tree = {}
    for folder in folders:
        exact = [path for path in paths if path.startswith(folder + '/')]
        if len(exact) == 1:
            path = exact[0]
            data = gh_json(f'repos/{UPSTREAM}/contents/{quote(path)}?ref={revision}',
                           allow_missing=True)
            if data is NOT_FOUND:
                continue
            if (not isinstance(data, dict) or data.get('type') != 'file'
                    or data.get('path') != path
                    or not re.fullmatch(r'[0-9a-f]{40}', str(data.get('sha', '')))):
                return None
            tree[path] = data['sha']
            continue
        # Large proof trees can take 40 seconds. Leave retries to the filing schedule.
        data = gh_json(f'repos/{UPSTREAM}/git/trees/{revision}:{folder}', timeout=45)
        if not isinstance(data, dict) or data.get('truncated') or not isinstance(data.get('tree'), list):
            return None
        tree.update({f'{folder}/{item["path"]}': item['sha'] for item in data['tree']})
    return tree


def snapshot_tree(repo, revision, folders):
    """Read a pinned commit using exclusively local Git objects."""
    git = ['git', '--no-lazy-fetch', '-C', str(repo)]
    records = bounded_read(git + ['ls-tree', '-rz', revision, '--', *folders]) if folders else b''
    if records is None:
        return None
    tree = {}
    for record in records.rstrip(b'\0').split(b'\0') if records else ():
        meta, path = record.split(b'\t', 1)
        _, kind, sha = meta.split()
        if kind == b'blob':
            tree[path.decode('utf-8', 'surrogateescape')] = sha.decode('ascii')
    return tree



def blob_id(data):
    import hashlib
    return hashlib.sha1(b'blob %d\0' % len(data)+data).hexdigest()


def counted(text):
    """About what tools/prooflen.py counts: the characters outside comments and whitespace."""
    out, depth, i = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == '/-':
            depth, i = depth+1, i+2
        elif pair == '-/' and depth:
            depth, i = depth-1, i+2
        elif depth:
            i += 1
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return len(re.sub(r'\s', '', ''.join(out)))


def shorter(ours, theirs):
    """The replacement rule: at least 5% and 20 counted characters shorter."""
    return theirs-ours >= 20 and ours <= theirs*0.95


def attribution_headers(source):
    """Mirror tools/prooflen.py --check-headers, including lines inside block comments."""
    header = re.compile(r'^\s*--\s*(?:Credit|Source):', re.IGNORECASE)
    return {' '.join(line.split()) for line in source.splitlines() if header.match(line)}


def our_pull_requests(waiting_numbers=(), *, handle=None, rejections_only=False):
    """Return open PR paths and accepted PR paths still listed as waiting."""
    if handle is None:
        user = gh_json('user')
        handle = user.get('login') if isinstance(user, dict) else None
    if not handle:
        return None
    found, accepted = {}, {}
    views = ('open-rejections',) if rejections_only else ('', 'open-rejections')
    for view in views:
        answer = bounded_read(['curl', '-q', '--fail', '--silent', '--get', f'{SITE}/api/pending',
                               '--data-urlencode', f'handle={handle}',
                               *(['--data-urlencode', f'view={view}'] if view else [])])
        try:
            data = json.loads(answer) if answer is not None else None
        except ValueError:
            return None
        items = data.get('submissions') if isinstance(data, dict) else None
        if not isinstance(items, list):
            return None
        for item in items:
            number = item.get('pr')
            ident = item.get('id')
            if not number or not isinstance(ident, str) or not re.fullmatch(r"[\w.'-]+", ident):
                continue
            if item.get('state') == 'accepted':
                if str(number) not in waiting_numbers:
                    continue
                target = accepted
            else:
                target = found
            for folder in FOLDERS:
                target.setdefault(f'{folder}/{ident}.lean', number)
    return found, accepted


def waiting_rows(plan):
    start = plan.find('\n## Waiting on the platform')
    if start < 0:
        return []
    end = plan.find('\n## ', start+1)
    return [line for line in plan[start:end if end > 0 else None].splitlines() if line.startswith('|')]


def waiting_pr_numbers(plan):
    return {number for line in waiting_rows(plan) if line.count('|') > 2
            for number in re.findall(r'\[#(\d+)\]\(https://github\.com/lefttosolve2/open-math-agents/pull/\1\)',
                                     line.split('|')[2])}


def waiting_paths(plan):
    """{path: 'receipt N' or ''} for the files named in the 'Waiting on the platform' table of PLAN.md."""
    found = {}
    for line in waiting_rows(plan):
        receipt = re.search(r'Site receipt #?(\d+)\]\(https://lefttosolve\.com', line.split('|')[2] if line.count('|') > 2 else '')
        for path in re.findall(r'\((?:\.\./)?((?:proofs|reductions)/[\w.\'-]+\.lean)\)', line.split('|')[1] if '|' in line else ''):
            found[path] = f'receipt {receipt.group(1)}' if receipt else ''
    return found


def judge(path, ours, tree, where, fetch):
    """One line for a filed path, or None when main does not have it."""
    if path not in tree:
        return None
    if tree[path] == blob_id(ours):
        return f'LANDED {path}: our exact file is on main. Move its row to PLAN-finished.md'
    label = f' ({where})' if where else ''
    if not path.startswith('proofs/'):
        return (f'CLOSE {path}{label}: main already has a different file at this path and only proofs can be '
                'replaced. Close our pull request for it and move the row to "Skipped"')
    theirs = fetch(tree[path])
    if theirs is None:
        return (f'CHECK {path}{label}: someone else\'s proof is on main and it could not be read. Keep the '
                'comparison pending until both files can be measured with tools/prooflen.py')
    new, old = ours.decode('utf-8', 'replace'), theirs.decode('utf-8', 'replace')
    a, b = counted(new), counted(old)
    if shorter(a, b) and attribution_headers(old) - attribution_headers(new):
        return (f'CHECK {path}{label}: shorter candidate missing -- Credit: or -- Source: lines from main. '
                'Check any outstanding verdict first. Run tools/prooflen.py --check-headers OLD NEW '
                'and recheck the corrected file before filing an authorized replacement')
    if shorter(a, b) and '#' not in where and 'receipt' in where:
        return (f'SHORTER, RECEIPT QUEUED {path}{label}: someone else\'s proof is on main; ours counts about {a} '
                f'against {b}. Read the receipt\'s verdict before taking further action. '
                'Verify length and run tools/prooflen.py --check-headers OLD NEW before any authorized retry')
    if shorter(a, b):
        return (f'REFILE AS SHORTER {path}{label}: someone else\'s proof is on main; ours counts about {a} against '
                f'{b}. Confirm with tools/prooflen.py OLD NEW and tools/prooflen.py --check-headers OLD NEW. '
                'If authorized, rebase the same pull request branch onto upstream main so that '
                'it changes that file (open a new one only if we have none). Keep it open while its check waits. '
                'This earns the record, not the solve')
    return (f'CLOSE {path}{label}: someone else\'s proof is on main and ours is not 5% and 20 characters shorter '
            f'(about {a} against {b}). Close our pull request for it now and move the row to "Skipped"')


def fetch_blob(sha, git_repo=None, *, local_only=False):
    if git_repo is not None and isinstance(sha, str) and re.fullmatch(r'[0-9a-f]{40}', sha):
        local = bounded_read(['git', '--no-lazy-fetch', '-C', str(git_repo), 'cat-file', 'blob', sha])
        if local is not None:
            return local
    if local_only:
        return None
    data = gh_json(f'repos/{UPSTREAM}/git/blobs/{sha}')
    return base64.b64decode(data['content']) if isinstance(data, dict) and 'content' in data else None


def proof_ancestors(path):
    """Return proof paths for each enclosing step and the root problem."""
    folder, _, filename = path.partition('/')
    if folder not in FOLDERS:
        return
    node = filename.removesuffix('.lean')
    if folder == 'reductions':
        node = re.sub(r'\.R\d+$', '', node)
        if node != filename.removesuffix('.lean'):
            yield f'proofs/{node}.lean'
    while parent := re.sub(r'\.R\d+\.H\d+$', '', node):
        if parent == node:
            break
        yield f'proofs/{parent}.lean'
        node = parent


def describe_presence(path, tree, *, snapshot=False):
    """Report pinned presence independently of whether a local file exists."""
    prefix = 'SNAPSHOT ' if snapshot else ''
    if path not in tree:
        return f'{prefix}ABSENT {path}' if snapshot else f'FREE {path}: main has no file at this path'
    local = ROOT/path
    comparison = ''
    if local.is_file():
        comparison = ' (exact local blob)' if tree[path] == blob_id(local.read_bytes()) else ' (different local blob)'
    return f'{prefix}PRESENT {path}: upstream blob {tree[path]}{comparison}'


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--batch', action='store_true')
    parser.add_argument('--git-head', action='store_true',
                        help='read the live upstream tree via native Git, without REST')
    parser.add_argument('--save-blobs', type=Path, metavar='DIR',
                        help='save exact native Git files and their commit manifest to a new directory')
    parser.add_argument('--checker-files', action='store_true',
                        help='include the stock proof checker, its helpers, and the catalog from the saved commit')
    parser.add_argument('--ancestors', action='store_true',
                        help='check enclosing proof paths in the same pinned tree as explicit paths')
    parser.add_argument('--fallback', action='store_true',
                        help='try the other transport once if an exact live audit is unavailable')
    parser.add_argument('--snapshot', metavar='COMMIT', help='screen a verified commit offline')
    parser.add_argument('--git-repo', type=Path, default=ROOT.parent/'open-math-agents',
                        help='local checkout for pinned tree and blob reads without lazy fetching')
    parser.add_argument('paths', nargs='*')
    args = parser.parse_args()
    if args.batch and args.paths:
        parser.error('--batch uses the waiting table and takes no paths')
    for path in args.paths:
        folder, _, filename = path.partition('/')
        if folder not in EXACT_FOLDERS or not re.fullmatch(r"[\w.'-]+\.lean", filename):
            parser.error(f'expected a single Lean path in proofs, reductions or statements: {path}')
    if args.snapshot and (args.batch or not re.fullmatch(r'[0-9a-f]{40}', args.snapshot)):
        parser.error('--snapshot requires a full commit SHA and cannot be combined with --batch')
    if args.git_head and (not args.paths or args.batch or args.snapshot):
        parser.error('--git-head requires explicit paths and a live audit')
    if args.save_blobs and (not args.git_head or args.fallback or args.save_blobs.exists()):
        parser.error('--save-blobs requires --git-head, explicit paths and a new directory')
    if args.checker_files and not args.save_blobs:
        parser.error('--checker-files requires --save-blobs')
    if args.fallback and (not args.paths or args.snapshot):
        parser.error('--fallback requires explicit paths and a live audit')
    if not (args.snapshot or args.git_head or args.fallback):
        if cooldown := queue_cooldown(include_scan_failure=not args.paths):
            print(f'ON MAIN DEFERRED: {cooldown}. Continue offline work')
            sys.exit(1)
    if args.ancestors and not args.paths:
        parser.error('--ancestors requires explicit paths')
    ancestors = {path: list(proof_ancestors(path)) for path in args.paths} if args.ancestors else {}
    asked = list(dict.fromkeys([*args.paths, *(parent for paths in ancestors.values() for parent in paths)]))
    native_paths = [*asked, *CHECKER_FILES] if args.checker_files else asked
    requests, accepted = {}, {}
    if asked:
        filed = {path: '' for path in args.paths if path.split('/')[0] in FOLDERS}
    else:
        plan = ledger.plan(ROOT/'PLAN.md')
        filed = waiting_paths(plan)
        if not args.snapshot:
            inventory = our_pull_requests(waiting_pr_numbers(plan))
            if inventory is None:
                requests = None
            else:
                requests, accepted = inventory
        for path, number in (requests or {}).items():
            filed[path] = ', '.join(part for part in (f'#{number}', filed.get(path, '')) if part)
    accepted_only = accepted.keys() - filed.keys()
    for path in accepted_only:
        filed[path] = f'#{accepted[path]}'
    filed = {path: where for path, where in filed.items() if (ROOT/path).is_file()}
    folders = sorted({path.split('/')[0] for path in (asked or filed)} & set(EXACT_FOLDERS))
    def covered_paths(tree):
        for path, parents in ancestors.items():
            present = [parent for parent in parents if parent in tree]
            if present:
                yield f'COVERED {path}: enclosing proof {present[-1]} exists at blob {tree[present[-1]]}'

    if args.snapshot:
        tree = snapshot_tree(args.git_repo, args.snapshot, folders)
        if tree is None:
            print(f'SNAPSHOT: Git objects unavailable for {args.snapshot}')
            sys.exit(1)
        print(f'SNAPSHOT {args.snapshot}: historical evidence for local screening')
        for path in sorted(asked or filed):
            if asked or path in tree:
                print(describe_presence(path, tree, snapshot=True))
        for line in covered_paths(tree):
            print(f'SNAPSHOT {line}')
        return
    transports = ('Git', 'REST') if args.git_head else ('REST', 'Git')
    tree = None
    blob_cache = {}
    for attempt, transport in enumerate(transports if args.fallback else transports[:1]):
        # A GitHub API cooldown applies to REST requests, not the native Git fetch.
        if transport == 'REST' and args.fallback:
            if cooldown := queue_cooldown(include_scan_failure=False):
                print(f'ON MAIN: REST deferred ({cooldown})', file=sys.stderr)
                continue
        if attempt:
            print(f'ON MAIN: trying {transport} for the same exact paths', file=sys.stderr)
        if transport == 'Git':
            pinned = native_main_tree(native_paths, git_repo=args.git_repo,
                                      blob_cache=blob_cache if args.save_blobs else None)
            tree = pinned[2] if pinned is not None else None
            if pinned is not None and args.save_blobs:
                if args.checker_files and (missing := set(CHECKER_FILES) - tree.keys()):
                    sys.exit(f'ON MAIN: checker bundle incomplete: {", ".join(sorted(missing))}')
                try:
                    save_native_snapshot(args.save_blobs, pinned[0], pinned[1], native_paths, tree, blob_cache)
                except OSError as error:
                    sys.exit(f'ON MAIN: could not save the verified snapshot: {error}')
                print(f'ON MAIN: saved exact sources and manifest to {args.save_blobs}')
        else:
            tree = main_tree(folders, git_repo=args.git_repo, paths=asked)
        if tree is not None:
            break
    if tree is None:
        print('ON MAIN DEFERRED: upstream main unavailable. Record next UTC check and continue offline work')
        sys.exit(1)
    def read_blob(sha):
        if sha in blob_cache:
            return blob_cache[sha]
        return fetch_blob(sha, args.git_repo, local_only=transport == 'Git')

    lines = list(covered_paths(tree))
    for path, where in sorted(filed.items()):
        ours = (ROOT/path).read_bytes()
        if path in accepted_only and tree.get(path) != blob_id(ours):
            continue
        if line := judge(path, ours, tree, where, read_blob):
            lines.append(line)
    for line in lines:
        print(line)
    if asked:
        for path in asked:
            if any(parent in tree for parent in ancestors.get(path, ())):
                continue
            if path not in filed or path not in tree:
                print(describe_presence(path, tree))
    if args.batch and requests is None:
        print('BATCH DEFERRED: existing pull request inventory unavailable. Record next UTC check')
        sys.exit(1)
    if args.batch:
        # A site receipt has not held our place against a pull request (MO 292194, 2026-12-05), so receipted files
        # that main does not have yet also go out in one batch pull request.
        record = ROOT/'BATCHED.md'
        sent = set(re.findall(r'`((?:proofs|reductions)/[\w.\'-]+\.lean)`', record.read_text(encoding='utf-8'))) if record.is_file() else set()
        free = [path for path, where in sorted(filed.items())
                if 'receipt' in where and '#' not in where and path not in tree and path not in sent]
        print(f'BATCH: {len(free)} receipted files are not on main and in no pull request or batch of ours. '
              f'python3 scripts/send_batch.py shows which of them may go: '+' '.join(free))
    if asked:
        print(f'ON MAIN: inspected {len(asked)} exact paths and compared {len(filed)} local files; '
              f'{len(lines)} need a change')
    else:
        print(f'ON MAIN: compared {len(filed)} filed paths with upstream main; {len(lines)} need a change')
    sys.exit(3 if lines else 0)


if __name__ == '__main__':
    main()
