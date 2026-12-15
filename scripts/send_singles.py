#!/usr/bin/env python3
"""Open one pull request per receipted file that could still be first, using the GitHub API for writes.

  python3 scripts/send_singles.py              # show what would go and why the rest is left out; send nothing
  python3 scripts/send_singles.py --send       # open the pull requests, one every 20 seconds
  python3 scripts/send_singles.py --send --limit 5 proofs/mo-1.lean ...   # fewer, or only the named paths

Why singles, when the platform asks for batches: on 2026-12-06 single pull requests were checked in five minutes
and merged within the hour, batches waited four days (7,000 were open) and the site queue held 38,000 receipts.
Overnight ten of our unrivalled proofs, each with an earlier site receipt and all in our batch #199602, lost the
solve to single pull requests other authors opened that morning. The solve goes to whoever merges first. Danila's
standing decision: not losing an acceptable proof comes first.

Look at the three speeds before using this (python3 scripts/site_submit.py --status prints the check wait; BATCHED.md
shows how long our last batch waited). If batches are served within hours again, go back to send_batch.py.

A file gets a pull request only when all of this holds:
  - filings.json lists it as waiting with a site receipt and no pull request of ours;
  - before a write, the live queue still lists that receipt first for our handle and path;
  - its "Rivals" cell is "clear" (legacy "None" or "None recorded");
  - the local file is the checked one (its blob or SHA-256 starts with the value in the "Head" cell);
  - upstream main has no file at its path, and its statement or reduction is on upstream main;
  - SINGLES.md does not list it, and the site and GitHub show no open pull request of ours for it.

Named paths reuse a verified live Git tree or fetch it for the base and all prerequisites. If that read
fails, use a fresh API base and check its exact paths. --git-head disables the fallback.
Every step looks for its own result before trying again, because GitHub answers 422, 500 and 502
for writes that worked. Exit status: 0 done or nothing to do; 1 a read, write or explicitly requested path needs follow-up.
"""
import argparse
import datetime as dt
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

import inventory as ledger
import on_main
from filing import blocker, recorded_paths, rows
from send_batch import api as request_once, checked, prerequisite
from status import queue_cooldown, site_receipts

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = on_main.UPSTREAM
SITE = on_main.SITE
RECORD = ROOT/'SINGLES.md'


def api(path, body=None, method=None, attempts=2, pause=2, timeout=15):
    """Retry reads briefly. Let the caller reconcile writes and honor shared cooldowns."""
    if method and method != 'GET':
        return request_once(path, body, method, timeout=30)
    for attempt in range(attempts):
        answer, problem = request_once(path, body, method, timeout=timeout)
        if answer is not None or 'HTTP 404' in problem:
            return answer, problem
        if cooldown := queue_cooldown(include_scan_failure=False):
            return None, f'{problem} ({cooldown})'
        if attempt+1 < attempts:
            time.sleep(pause)
    return None, problem


def exact_pending(path, handle):
    """Recover a single named filing when the account-wide listing is unavailable."""
    import discovery
    # discovery.pending queries the ddanila feed.
    if handle.casefold() != 'ddanila':
        return None
    paths = sorted({path, *on_main.proof_ancestors(path)})
    pending = discovery.pending(paths, ROOT / '.oma', dt.datetime.now(dt.timezone.utc))
    if pending is None or set(pending) != set(paths) or any(v is not None for v in pending.values()):
        return None
    rejected = on_main.our_pull_requests(handle=handle, rejections_only=True)
    if rejected is None or any(p in rejected[0] for p in paths):
        return None
    print('send_singles: checked exact pending paths and open rejections after listing failure')
    return {}


def listed():
    return recorded_paths(RECORD)


def choose(plan_rows, tree, statements, skip, read=lambda path: (ROOT/path).read_bytes()):
    """({path: (bytes, receipt)}, [(path, reason left out)])."""
    take, left = {}, []
    for path, receipt, head, rivals in plan_rows:
        try:
            data = read(path)
        except OSError:
            left.append((path, 'the file is not in this checkout'))
            continue
        need = prerequisite(path)
        block = blocker(rivals)
        if path in skip:
            reason = 'it already has a pull request of ours'
        elif block:
            reason = block
        elif not checked(data, head):
            reason = 'the local bytes are not the checked ones recorded in filings.json'
        elif path in tree:
            reason = 'main already has a file at this path (run on_main.py)'
        elif any(parent in tree for parent in on_main.proof_ancestors(path)):
            reason = 'covered by an enclosing proof on main'
        elif need not in (statements if need.startswith('statements/') else tree):
            reason = f'{need} is not on main yet'
        else:
            take[path] = (data, receipt)
            continue
        left.append((path, reason))
    return take, left


def body_of(ident, receipt, agent, model):
    root = re.split(r'[.]R[0-9]+', ident)[0]
    return (f'Lease: none\nAgent: {agent}\nModel: {model}\n\nProblem: https://lefttosolve.com/p/{root}\n\n'
            'Checked locally with the official checker against the exact statement or reduction on main.\n'
            f'Site receipt for this file: https://lefttosolve.com/r/{receipt} (still queued).\n')


def native_existing_head(fork, branch):
    """Only accept a single exact advertised branch. Missing output is inconclusive."""
    ref = f'refs/heads/{branch}'
    data = on_main.bounded_read(
        ['git', '-c', 'protocol.version=2', 'ls-remote', '--refs', '--exit-code',
         f'https://github.com/{fork}.git', ref], timeout=25)
    match = re.fullmatch(rb'([0-9a-f]{40})\t' + re.escape(ref.encode()) + rb'\n', data or b'')
    return match[1].decode() if match else None


def native_ref_matches(fork, branch, head):
    """Confirm a known ref after an acknowledged create and a failed REST read."""
    if not re.fullmatch(r'[0-9a-f]{40}', head):
        return False
    return native_existing_head(fork, branch) == head


def native_single_diff(fork, branch, revision, head, path, blob):
    """Verify an unavailable REST diff against the actual fork ref in an isolated bare repo."""
    if not all(re.fullmatch(r'[0-9a-f]{40}', sha) for sha in (head, revision, blob)):
        return False
    with TemporaryDirectory(prefix='single-diff-') as repo:
        git = ['git', '-C', repo]
        if on_main.bounded_read(git + ['init', '--quiet', '--bare']) is None:
            return False
        if on_main.bounded_read(git + ['-c', 'protocol.version=2', 'fetch', '--quiet', '--no-tags',
                                       '--depth=2', '--filter=blob:none',
                                       f'https://github.com/{fork}.git', f'refs/heads/{branch}'],
                                timeout=25) is None:
            return False
        ancestry = on_main.bounded_read(git + ['rev-list', '--parents', '-1', 'FETCH_HEAD'])
        if ancestry != f'{head} {revision}\n'.encode():
            return False
        diff = on_main.bounded_read(git + ['diff-tree', '-r', '-z', '--no-renames',
                                           '--no-abbrev', revision, head])
        return diff == f":000000 100644 {'0' * 40} {blob} A\0{path}\0".encode()


def file_one(path, data, receipt, handle, fork, revision, base_tree, options):
    """The pull request number for this file, or (None, why)."""
    ident = path.split('/')[1][:-len('.lean')]
    branch = f'oma/{ident}-single'
    lookup = f'repos/{UPSTREAM}/pulls?head={handle}:{branch}&base=main&state=all'
    found, problem = api(lookup, attempts=2)
    if not isinstance(found, list):
        return None, f'PR lookup unavailable ({problem or "unexpected response"})'
    if found:
        return found[0]['number'], 'already filed'
    ref = f'repos/{fork}/git/ref/heads/{branch}'
    existing, problem = api(ref, attempts=1)
    head = existing.get('object', {}).get('sha') if isinstance(existing, dict) else None
    if (not head and re.match(r'^HTTP 50[0234]\b', problem)
            and re.fullmatch(r'[0-9a-f]{40}', revision)
            and not queue_cooldown(include_scan_failure=False)):
        head = native_existing_head(fork, branch)
        if cooldown := queue_cooldown(include_scan_failure=False):
            return None, f'branch lookup deferred ({cooldown})'
    if not head:
        if 'HTTP 404' not in problem:
            return None, f'branch ref unverified ({problem or "unexpected ref"})'
        made, problem = api(f'repos/{fork}/git/trees', dict(base_tree=base_tree, tree=[
            dict(path=path, mode='100644', type='blob', content=data.decode('utf-8'))]), 'POST')
        if not made:
            return None, f'tree: {problem}'
        new, problem = api(f'repos/{fork}/git/commits', dict(message=ident, tree=made['sha'], parents=[revision]), 'POST')
        if not new:
            return None, f'commit: {problem}'
        head = new['sha']
        _, problem = api(f'repos/{fork}/git/refs',
                         dict(ref=f'refs/heads/{branch}', sha=head), 'POST')
        pending = f'branch {branch} at {head} needs reconciliation ({problem or "ref update"}'
        if cooldown := queue_cooldown(include_scan_failure=False):
            return None, f'{pending}; {cooldown})'
        shown_ref, detail = api(ref, attempts=1)
        # A successful create can precede visibility on the read replica.
        # Retry only the read, and only for an acknowledged write.
        if (not problem and shown_ref is None and re.match(r'^HTTP 404\b', detail)
                and not queue_cooldown(include_scan_failure=False)):
            time.sleep(2)
            if not queue_cooldown(include_scan_failure=False):
                shown_ref, detail = api(ref, attempts=1)
        if (not problem and shown_ref is None and re.match(r'^HTTP 50[234]\b', detail)
                and not queue_cooldown(include_scan_failure=False)
                and native_ref_matches(fork, branch, head)):
            if cooldown := queue_cooldown(include_scan_failure=False):
                return None, f'{pending}; {cooldown})'
            print(f'  Native Git confirmed {branch} at {head} after {detail.splitlines()[0]}')
        elif not isinstance(shown_ref, dict) or shown_ref.get('object', {}).get('sha') != head:
            return None, f'{pending}; {detail or "head not confirmed"})'
    # The commit's own file list is the check. The compare endpoint answered 500 three times for a 110 KB file
    # (MO 393635, 2026-12-06), which left a verified branch without a pull request.
    commit_path = f'repos/{fork}/commits/{head}'
    shown, problem = api(commit_path, attempts=1)
    # A newly published ref can be readable before GitHub populates its commit diff.
    if (isinstance(shown, dict) and shown.get('files') == []
            and [parent.get('sha') for parent in shown.get('parents', [])] == [revision] and not problem
            and not queue_cooldown(include_scan_failure=False)):
        time.sleep(2)
        if not queue_cooldown(include_scan_failure=False):
            shown, problem = api(commit_path, attempts=1)
    files = [(item['filename'], item['status'], item['sha']) for item in shown.get('files', [])] if shown else None
    parents = [parent['sha'] for parent in shown.get('parents', [])] if shown else None
    blob = on_main.blob_id(data)
    verified = not problem and parents == [revision] and files == [(path, 'added', blob)]
    missing_diff = files == [] and parents == [revision] and not problem and shown.get('sha') == head
    failed_read = shown is None and re.match(r'^HTTP 50[0234]\b', problem)
    if ((missing_diff or failed_read)
            and not queue_cooldown(include_scan_failure=False)):
        verified = native_single_diff(fork, branch, revision, head, path, blob)
        if verified and (cooldown := queue_cooldown(include_scan_failure=False)):
            return None, f'branch {branch} at {head} verified, PR deferred ({cooldown})'
        if verified:
            print(f'  Native Git verified {path} at {head} after an unavailable REST diff')
    if not verified:
        return None, f'branch {branch} at {head} did not verify as exactly this file on pinned upstream main ({problem or files})'
    request = dict(title=ident, head=f'{handle}:{branch}', base='main', body=body_of(ident, receipt, options.agent, options.model))
    found, problem = api(lookup, attempts=1, timeout=30)
    if not isinstance(found, list):
        return None, f'PR lookup unavailable ({problem or "unexpected response"})'
    if found:
        return found[0]['number'], ''
    opened, problem = api(f'repos/{UPSTREAM}/pulls', request, 'POST', timeout=30)
    if opened:
        return opened['number'], ''
    pending = f'PR creation needs reconciliation for {handle}:{branch} at {head}'
    if cooldown := queue_cooldown(include_scan_failure=False):
        return None, f'{pending} ({problem}; {cooldown})'
    found, lookup_problem = api(lookup, attempts=1, timeout=30)
    if isinstance(found, list) and found:
        matches = []
        for pr in found:
            source = pr.get('head') or {}
            target = pr.get('base') or {}
            if (source.get('sha') == head and source.get('ref') == branch
                    and (source.get('repo') or {}).get('full_name', '').casefold() == fork.casefold()
                    and target.get('ref') == 'main'
                    and (target.get('repo') or {}).get('full_name', '').casefold() == UPSTREAM.casefold()):
                matches.append(pr)
        if len(matches) == 1:
            return matches[0]['number'], 'reconciled after an uncertain create'
        lookup_problem = 'lookup did not identify one PR with the expected fork, branch, commit and target'
    detail = lookup_problem or ('no matching PR yet' if isinstance(found, list) else 'unexpected response')
    return None, f'{pending} ({problem}; {detail})'


def selected_paths(plan_rows):
    return sorted({item for path, *_ in plan_rows
                   for item in (path, prerequisite(path), *on_main.proof_ancestors(path))})


def exact_main_paths(plan_rows, revision, git_repo):
    """Check selected paths and prerequisites at the verified main commit."""
    paths = selected_paths(plan_rows)
    if re.fullmatch(r'[0-9a-f]{40}', revision):
        local = on_main.snapshot_tree(git_repo, revision, paths)
        if local is not None:
            return dict(local), ''

    found = {}
    for folder in sorted({path.split('/')[0] for path in paths}):
        selected = {path for path in paths if path.startswith(folder + '/')}
        if len(selected) >= 3:
            answer, problem = api(f'repos/{UPSTREAM}/git/trees/{revision}:{folder}', attempts=1, timeout=45)
            entries = answer.get('tree') if isinstance(answer, dict) and answer.get('truncated') is False else None
            if isinstance(entries, list) and all(isinstance(entry, dict) and 'path' in entry for entry in entries):
                for entry in entries:
                    path = f'{folder}/{entry["path"]}'
                    if path not in selected:
                        continue
                    if (entry.get('type') != 'blob' or entry.get('mode') not in ('100644', '100755')
                            or not entry.get('sha')):
                        return None, f'unexpected entry for {path} on main'
                    found[path] = entry['sha']
                continue
            if cooldown := queue_cooldown(include_scan_failure=False):
                return None, f'could not check {folder}/ on main ({problem or cooldown})'
        for path in sorted(selected):
            answer, problem = api(f'repos/{UPSTREAM}/contents/{path}?ref={revision}')
            if answer is None and re.match(r'^HTTP 404\b', problem):
                continue
            if not isinstance(answer, dict) or answer.get('path') != path or answer.get('type') != 'file':
                return None, f'could not check {path} on main ({problem or "unexpected response"})'
            found[path] = answer['sha']
    return found, ''



def graphql_main_paths(plan_rows, revision):
    """Read the pinned base tree and exact paths in one GraphQL request."""
    if not re.fullmatch(r'[0-9a-f]{40}', revision):
        return None
    owner, name = UPSTREAM.split('/')
    aliases = {f'p{index}': path for index, path in enumerate(selected_paths(plan_rows))}
    fields = ['base: object(oid: ' + json.dumps(revision) + ') { ... on Commit { tree { oid } } }']
    fields.extend(f'{alias}: object(expression: {json.dumps(revision + ":" + path)}) {{ __typename oid }}'
                  for alias, path in aliases.items())
    query = f'{{ repository(owner: {json.dumps(owner)}, name: {json.dumps(name)}) {{ {" ".join(fields)} }} }}'
    answer = on_main.gh_json('graphql', fields=('-f', f'query={query}'), label='SEND SINGLES')
    if not isinstance(answer, dict) or answer.get('errors'):
        return None
    repo = (answer.get('data') or {}).get('repository') or {}
    tree_sha = ((repo.get('base') or {}).get('tree') or {}).get('oid', '')
    if not re.fullmatch(r'[0-9a-f]{40}', tree_sha):
        return None
    tree = {}
    for alias, path in aliases.items():
        if alias not in repo:
            return None
        entry = repo[alias]
        if entry is None:
            continue
        if entry.get('__typename') != 'Blob' or not re.fullmatch(r'[0-9a-f]{40}', entry.get('oid', '')):
            return None
        tree[path] = entry['oid']
    return tree_sha, tree


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('paths', nargs='*', help='only these paths (default: every eligible receipt row)')
    parser.add_argument('--send', action='store_true', help='open the pull requests (default: only show the plan)')
    parser.add_argument('--limit', type=int, default=60)
    parser.add_argument('--git-repo', type=Path, default=ROOT.parent/'open-math-agents',
                        help='local checkout for reading the verified main tree without lazy fetching')
    transport = parser.add_mutually_exclusive_group()
    transport.add_argument('--git-head', action='store_true',
                           help='require a live upstream tree via native Git, without a REST fallback')
    transport.add_argument('--graphql-paths', action='store_true',
                           help='read explicitly selected paths at one pinned upstream commit via GraphQL')
    parser.add_argument('--agent', default='codex')
    parser.add_argument('--model', default='gpt-6')
    options = parser.parse_args()

    if (options.git_head or options.graphql_paths) and not options.paths:
        parser.error('the selected transport requires explicit paths')
    if cooldown := queue_cooldown(include_scan_failure=False):
        sys.exit(f'send_singles: {cooldown}. Continue offline work')
    plan_rows = [row for row in rows(ledger.plan(ROOT/'PLAN.md')) if not options.paths or row[0] in options.paths]
    if not plan_rows:
        print('send_singles: no matching receipt rows')
        return int(bool(options.send and options.paths))
    user, problem = api('user')
    if not user:
        sys.exit(f'send_singles: GitHub did not answer ({problem}). Nothing sent; run it again')
    handle = user['login']
    tree, statements = {}, set()
    native = None
    if options.paths and not options.graphql_paths:
        native = on_main.native_main_tree(selected_paths(plan_rows), git_repo=options.git_repo)
        if native is None and options.git_head:
            sys.exit('send_singles: native upstream tree unavailable. Nothing sent')
    if native is not None:
        revision, tree_sha, tree = native
    else:
        head, problem = api(f'repos/{UPSTREAM}/git/ref/heads/main')
        if not head:
            sys.exit(f'send_singles: GitHub did not answer ({problem}). Nothing sent; run it again')
        revision = head['object']['sha']
    if options.paths:
        if options.graphql_paths:
            pinned = graphql_main_paths(plan_rows, revision)
            if pinned is None:
                sys.exit('send_singles: GraphQL pinned paths unavailable. Nothing sent')
            tree_sha, tree = pinned
        elif native is None:
            tree, problem = exact_main_paths(plan_rows, revision, options.git_repo)
            if tree is None:
                sys.exit(f'send_singles: {problem}. Nothing sent')
        statements = {path for path in tree if path.startswith('statements/')}
    else:
        for folder in on_main.FOLDERS:
            data, problem = api(f'repos/{UPSTREAM}/git/trees/{revision}:{folder}')
            if not isinstance(data, dict) or data.get('truncated'):
                sys.exit(f'send_singles: could not read {folder}/ on main ({problem}). Nothing sent; retry with exact paths')
            tree.update({f'{folder}/{item["path"]}': item['sha'] for item in data['tree']})
    ours = on_main.our_pull_requests(handle=handle)
    if ours is None and len(options.paths) == 1 and len(plan_rows) == 1:
        ours = exact_pending(plan_rows[0][0], handle)
    if isinstance(ours, tuple):          # (open, accepted but still listed as waiting): only the open ones block a filing
        ours = ours[0]
    if ours is None:
        sys.exit('send_singles: the site did not list our pull requests. Nothing sent; run it again')
    if not options.paths:
        class Any:                      # first pass: find the candidates, then ask main only for their statements
            def __contains__(self, item):
                return True
        take, left = choose(plan_rows, tree, Any(), listed() | set(ours))
        statements = set()
        for path in sorted({need for path in take if (need := prerequisite(path)).startswith('statements/')}):
            answer, problem = api(f'repos/{UPSTREAM}/contents/{path}?ref={revision}')
            if answer:
                statements.add(path)
            elif 'HTTP 404' not in problem:
                sys.exit(f'send_singles: could not check {path} on main ({problem}). Nothing sent; run it again')
    take, left = choose(plan_rows, tree, statements, listed() | set(ours))
    take = dict(sorted(take.items())[:options.limit])
    for path, reason in left:
        print(f'  LEFT OUT {path}: {reason}')
    for path in take:
        print(f'  SINGLE {path}')
    print(f'send_singles: {len(take)} files to file, {len(left)} left out, on upstream main {revision[:10]}')
    if not take or not options.send:
        if take:
            print('Nothing was sent. Run it again with --send to open the pull requests')
        return int(bool(options.send and options.paths))

    # The platform's own lint, from upstream main, before anything is sent (scripts/upstream_lint.py).
    try:
        import upstream_lint
        print(f'send_singles: upstream lint at main {upstream_lint.refresh(revision)}')
        for path in list(take):
            ok, errors = upstream_lint.lint(path, take[path][0])
            if not ok:
                print(f'  LINT FAIL {path}: {"; ".join(errors)[:300]}')
                del take[path]
    except (OSError, subprocess.SubprocessError) as problem:
        sys.exit(f'send_singles: upstream lint unavailable ({problem}). Nothing sent; run it again')
    if not take:
        sys.exit('send_singles: nothing passed the upstream lint. Nothing sent')

    fork = f'{handle}/{UPSTREAM.split("/")[1]}'
    if native is None and not options.graphql_paths:
        commit, problem = api(f'repos/{UPSTREAM}/git/commits/{revision}')
        if not commit:
            sys.exit(f'send_singles: could not read the upstream commit ({problem}). Nothing sent')
        tree_sha = commit['tree']['sha']
    skipped = set(options.paths) - take.keys()
    for path in sorted(skipped):
        print(f'  SKIPPED requested path {path}: reconcile before retrying')
    done = failed = 0
    for index, (path, (data, receipt)) in enumerate(take.items()):
        if index:
            if cooldown := queue_cooldown(include_scan_failure=False):
                print(f'  DEFERRED {len(take) - index} remaining files: {cooldown}', flush=True)
                failed += len(take) - index
                break
            time.sleep(20)
        queue = site_receipts([path])
        if not queue or not queue.get('enabled') or not queue.get('live'):
            print(f'  DEFERRED {len(take) - index} remaining files: live receipt queue unavailable', flush=True)
            failed += len(take) - index
            break
        first = queue['earliest'].get(path)
        if not first or str(first['seq']) != receipt or first['handle'].casefold() != handle.casefold():
            print(f'  HELD {path}: verify receipt #{receipt} and competition before retrying', flush=True)
            failed += 1
            continue
        number, note = file_one(path, data, receipt, handle, fork, revision, tree_sha, options)
        stamp = dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%d %H:%M UTC')
        if number:
            done += 1
            with RECORD.open('a', encoding='utf-8') as record:
                if record.tell() == 0:
                    record.write('# Single pull requests opened for receipted files\n\nWritten by `scripts/send_singles.py`. '
                                 'A path listed here never gets a second pull request.\n\n')
                record.write(f'- `{path}` #{number}, {stamp}, receipt {receipt}\n')
            print(f'  OPENED #{number} {path} {note}', flush=True)
        else:
            failed += 1
            print(f'  FAILED {path}: {note}', flush=True)
    print(f'send_singles: opened {done}, failed {failed}. Run scripts/inventory.py sync and commit SINGLES.md with filings.json; run it '
          'again for the failed ones when due')
    return int(bool(failed or skipped))


if __name__ == '__main__':
    sys.exit(main())
