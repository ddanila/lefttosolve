#!/usr/bin/env python3
"""Read one wiki lead list with a bounded request and a local screening cache."""

import argparse
from contextlib import redirect_stdout
import datetime as dt
import fcntl
import json
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory

from site_submit import ROOT, clean, read_cooldown, response_headers, write_cooldown

CACHE_DIRECTORY = ROOT / '.oma/wiki-leads'
ENDPOINTS = {'reuse': 'reuse?ok=1', 'ready': 'frontier?ready=1',
             'one-open': 'frontier?maxOpen=1'}


def fetch(endpoint):
    with TemporaryDirectory() as directory:
        headers = Path(directory) / 'headers'
        diagnostic = {}
        try:
            result = subprocess.run(
                ['curl', '--disable', '--silent', '--connect-timeout', '5', '--max-time', '12',
                 '--dump-header', str(headers), '--write-out', '\n%{http_code}',
                 'https://wiki.lefttosolve.com/api/' + endpoint],
                capture_output=True, timeout=13,
            )
            body, _, code = result.stdout.rpartition(b'\n')
            diagnostic.update(http_status=code.decode('ascii', errors='replace'),
                              curl_exit=result.returncode)
            if result.returncode == 0 and code == b'200':
                payload = json.loads(body)
                if isinstance(payload, (dict, list)):
                    return payload, diagnostic
                diagnostic['error'] = 'InvalidWikiResponse'
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            diagnostic['error'] = type(error).__name__
        finally:
            diagnostic.update({key: clean(value) for key, value in response_headers(headers).items()})
    return None, diagnostic


def read_leads(directory, kind, *, local_only=False, offset=0):
    if offset < 0:
        raise ValueError('offset must be nonnegative')
    suffix = f'-{offset}' if offset else ''
    cache = directory / f'{kind}{suffix}.json'
    endpoint = ENDPOINTS[kind] + (f'&offset={offset}' if offset else '')
    cooldown = directory / 'retry-after'
    now = dt.datetime.now(dt.timezone.utc)
    diagnostic = {}
    if not local_only:
        directory.mkdir(parents=True, exist_ok=True)
        with (directory / 'lock').open('a') as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                diagnostic['error'] = 'wiki lookup already running'
            else:
                retry = read_cooldown(cooldown, now)
                if retry is None:
                    payload, diagnostic = fetch(endpoint)
                    retry_after = diagnostic.get('retry-after', '')
                    exhausted = diagnostic.get('x-ratelimit-remaining') == '0'
                    if payload is None or retry_after or exhausted:
                        delay = 300 if diagnostic.get('http_status') == '429' or exhausted else 120
                        reset = diagnostic.get('x-ratelimit-reset', '') if exhausted else ''
                        write_cooldown(cooldown, delay, retry_after, reset)
                        retry = read_cooldown(cooldown, now)
                    if payload is not None:
                        record = {'observed_utc': dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds'),
                                  'leads': payload}
                        temporary = cache.with_suffix('.tmp')
                        temporary.write_text(json.dumps(record), encoding='utf-8')
                        temporary.replace(cache)
                        return {'source': 'live', 'next_retry_utc': retry, **diagnostic, **record}
                diagnostic['next_retry_utc'] = retry
    try:
        record = json.loads(cache.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {'source': 'unavailable', **diagnostic}
    return {'source': 'cache', **diagnostic, **record}


def screen_leads(payload, directory, repo, revision, *, include_unadapted=False):
    """Compare lead paths with one local Git tree and inspect saved adaptations."""
    env = {**os.environ, 'GIT_NO_LAZY_FETCH': '1'}

    def git(*args):
        return subprocess.run(['git', '-C', str(repo), *args], env=env, text=True,
                              capture_output=True, check=True, timeout=10).stdout

    commit = git('rev-parse', '--verify', '--end-of-options', revision + '^{commit}').strip()
    paths = set(git('ls-tree', '-r', '--name-only', commit, '--',
                    'proofs', 'reductions', 'statements').splitlines())
    return screen_tree_paths(payload, directory, commit, paths, include_unadapted=include_unadapted)


def screen_tree_paths(payload, directory, commit, paths, *, include_unadapted=False):
    reduced = {
        'proofs/' + match[1] + '.lean'
        for path in paths
        if (match := re.fullmatch(r'reductions/(.+)\.R[0-9]+\.lean', path))
    }
    if not isinstance(payload, dict):
        return {'commit': commit, 'candidates': []}

    candidates = [(row.get('target'), row.get('openFile'), row.get('openName'), row.get('openId'))
                  for row in payload.get('candidates', [])]
    candidates += [
        (f"proofs/{leaf['node']}.lean", leaf.get('file'), leaf.get('name'), leaf.get('reuseOpenId'))
        for row in payload.get('items', []) for leaf in row.get('leaves', [])
        if leaf.get('node') and (leaf.get('ready') or include_unadapted)
    ]
    screened = []
    for target, prerequisite, expected, adaptation in candidates:
        if not target or not prerequisite:
            continue
        ancestor = Path(target).stem
        ancestor_proof = None
        while match := re.fullmatch(r'(.+)\.R[0-9]+\.H[0-9]+', ancestor):
            ancestor = match[1]
            candidate_path = f'proofs/{ancestor}.lean'
            if candidate_path in paths:
                ancestor_proof = candidate_path
                break
        declaration = None
        foreign_statements = None
        if isinstance(adaptation, int) and expected:
            path = directory / f'{adaptation}.lean'
            try:
                source = path.read_text(encoding='utf-8')
            except (OSError, UnicodeError):
                pass
            else:
                match = re.search(r'(?m)^[ \t]*theorem[ \t]+OMA\.solution\s*:\s*([\w.]+)', source)
                if match and match[1].startswith('OMA.'):
                    declaration = match[1]
                stem = re.split(r'\.R[0-9]+\.', Path(target).stem, maxsplit=1)[0]
                expected_statement = 'OMA.S_' + re.sub(r'[^\w]', '_', stem)
                opened_statements = set(re.findall(
                    r'(?m)^\s*open\s+(OMA\.S_[\w]+)\b', source))
                foreign_statements = sorted(opened_statements - {expected_statement})
        screened.append({
            'target': target,
            'prerequisite': prerequisite,
            'adaptation': adaptation,
            'proof_present': target in paths,
            'ancestor_proof': ancestor_proof,
            'reduction_present': target in reduced,
            'prerequisite_present': prerequisite in paths,
            'declared_target': declaration,
            'declaration_matches': declaration == expected if declaration else None,
            'foreign_statements_opened': foreign_statements,
        })
    return {'commit': commit, 'candidates': screened}


def live_tree_paths(directory, repo):
    from on_main import (EXACT_FOLDERS, advertised_main_revision, native_main_tree,
                         reuse_live_git_tree)

    cache = directory / 'upstream-paths.json'
    with redirect_stdout(sys.stderr):
        revision = advertised_main_revision()
        pinned = None
        if revision is not None:
            try:
                saved = json.loads(cache.read_text(encoding='utf-8'))
                paths = saved['paths']
                if (saved['commit'] == revision and isinstance(paths, list)
                        and all(isinstance(path, str) for path in paths)):
                    print(f'WIKI: verified cached upstream paths at {revision}')
                    return revision, paths
            except (OSError, ValueError, KeyError, TypeError):
                pass
            pinned = reuse_live_git_tree(repo, EXACT_FOLDERS, revision=revision)
        if pinned is None:
            pinned = native_main_tree(EXACT_FOLDERS)
    if pinned is None:
        return None
    commit, _, tree = pinned
    paths = sorted(tree)
    temporary = None
    try:
        directory.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(mode='w', encoding='utf-8', dir=directory, delete=False) as out:
            temporary = Path(out.name)
            json.dump({'commit': commit, 'paths': paths}, out)
        temporary.replace(cache)
    except OSError as error:
        print(f'WIKI: could not save upstream path cache: {error}', file=sys.stderr)
    finally:
        if temporary is not None:
            try:
                temporary.unlink(missing_ok=True)
            except OSError:
                pass
    return commit, paths


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('list', choices=ENDPOINTS)
    parser.add_argument('--local-only', action='store_true', help='read the saved list without a network request')
    parser.add_argument('--screen-tree', type=Path, metavar='REPO',
                        help='annotate leads using a local platform repository and cached adaptations')
    parser.add_argument('--live-tree', action='store_true',
                        help='try verified upstream main before using the local screening revision')
    parser.add_argument('--include-unadapted', action='store_true',
                        help='include frontier leaves without a ready adaptation in tree screening')
    parser.add_argument('--offset', type=int, default=0, help='start at a later result in the list')
    parser.add_argument('--revision', default='refs/remotes/upstream/main',
                        help='local revision used by --screen-tree')
    args = parser.parse_args()
    if args.offset < 0:
        parser.error('--offset must be nonnegative')
    if args.live_tree and (not args.screen_tree or args.local_only):
        parser.error('--live-tree requires --screen-tree and cannot be combined with --local-only')
    report = read_leads(CACHE_DIRECTORY, args.list, local_only=args.local_only, offset=args.offset)
    if args.screen_tree and report['source'] != 'unavailable':
        try:
            pinned = live_tree_paths(CACHE_DIRECTORY, args.screen_tree) if args.live_tree else None
            if pinned is not None:
                commit, paths = pinned
                screening = screen_tree_paths(report['leads'], CACHE_DIRECTORY, commit, paths,
                                              include_unadapted=args.include_unadapted)
                screening['source'] = 'live'
            else:
                screening = screen_leads(report['leads'], CACHE_DIRECTORY, args.screen_tree,
                                         args.revision, include_unadapted=args.include_unadapted)
                screening['source'] = 'local'
                if args.live_tree:
                    screening['live_error'] = 'upstream tree unavailable'
            report['screening'] = screening
        except (OSError, subprocess.SubprocessError) as error:
            report['screening'] = {'error': type(error).__name__}
            print(json.dumps(report))
            sys.exit(2)
    print(json.dumps(report))
    sys.exit(2 if report['source'] == 'unavailable' else 0)
