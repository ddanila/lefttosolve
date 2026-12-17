#!/usr/bin/env python3
"""Run the platform's own lint (tools/lint.py on upstream main) on proof files before filing them.

    python3 scripts/upstream_lint.py proofs/<id>.lean [...]

It keeps a shallow, blobless, sparse clone of upstream main in .oma/upstream-lint (tools, data, content, reductions,
statements), updates it, copies each file to its own path there and runs `tools/lint.py FILE data/catalog.json`,
exactly as the check-proof workflow does before compiling. Exit status 1 if any file fails.

Lint catches a file whose `theorem OMA.solution` states something other than the target named by its path, a wrong
parent import, and extra mentions of the solution. On 2026-12-10 three wiki reuse files were filed without it
and all three were rejected in four seconds: the wiki had not renamed their solution statements.
It does not compile anything: a file that passes still needs the official checker.
"""
import json
import os
import re
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
CLONE = ROOT / '.oma' / 'upstream-lint'
UPSTREAM = 'https://github.com/lefttosolve2/open-math-agents.git'


def git(*args, check=True, repo=None, timeout=300):
    # Git can leave a transport helper running if only its parent is killed.
    cmd = ['git', '-C', str(repo or CLONE), *args]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=True) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.communicate()
            raise
        result = subprocess.CompletedProcess(cmd, proc.returncode, stdout, stderr)
        if check:
            result.check_returncode()
        return result


def fetch_main():
    options = ('-q', '--no-tags', '--no-auto-maintenance', '--depth=1', '--filter=blob:none')
    try:
        git('fetch', *options, 'origin', 'refs/heads/main', timeout=75)
    except subprocess.TimeoutExpired:
        print('Lint fetch timed out. Fetching main in a fresh bare repository.', file=sys.stderr)
        # A long-lived shallow checkout can stall during negotiation. Import
        # just the new tree locally and let sparse checkout obtain its blobs.
        with TemporaryDirectory(prefix='lint-main-') as tmp:
            git('init', '-q', '--bare', repo=tmp)
            git('config', 'uploadpack.allowFilter', 'true', repo=tmp)
            git('fetch', *options, UPSTREAM, 'refs/heads/main:refs/heads/main',
                repo=tmp, timeout=75)
            revision = git('rev-parse', 'refs/heads/main^{commit}', repo=tmp).stdout.strip()
            url = Path(tmp).resolve().as_uri()
            try:
                git('fetch', *options, '--no-write-fetch-head', url, 'refs/heads/main', timeout=30)
            finally:
                # A filtered fetch registers its URL as a promisor remote.
                git('config', '--local', '--remove-section', 'remote.' + url, check=False)
            return revision
    return git('rev-parse', 'FETCH_HEAD^{commit}').stdout.strip()


def refresh(revision=None):
    """Reuse the lint checkout only at a main commit verified by the caller."""
    if revision and re.fullmatch('[0-9a-f]{40}', revision) and (CLONE / '.git').is_dir():
        if (git('rev-parse', 'HEAD').stdout.strip() == revision
                and not git('status', '--porcelain', '--untracked-files=all', '--',
                            'tools', 'data', 'content').stdout
                and not git('diff', '--quiet', 'HEAD', '--', 'reductions', 'statements',
                            check=False).returncode):
            return revision[:12]
    if not (CLONE / '.git').is_dir():
        CLONE.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(['git', 'clone', '-q', '--depth=1', '--filter=blob:none', '--sparse', UPSTREAM, str(CLONE)],
                       check=True, timeout=600)
        git('sparse-checkout', 'set', 'tools', 'data', 'content', 'reductions', 'statements')
    target = fetch_main()
    git('checkout', '-q', '--force', '--detach', target)
    return git('rev-parse', '--short', 'HEAD').stdout.strip()


def lint(path, data=None):
    """Lint the bytes to be filed (data) at their repository path, or the file on disk when data is None."""
    rel = Path(path).as_posix() if data is not None else Path(path).resolve().relative_to(ROOT).as_posix()
    target = CLONE / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data if data is not None else (ROOT / rel).read_bytes())
    try:
        out = subprocess.run([sys.executable, '-I', 'tools/lint.py', rel, 'data/catalog.json'], cwd=CLONE,
                             capture_output=True, text=True, timeout=120)
    finally:
        target.unlink()
    try:
        result = json.loads(out.stdout)
    except ValueError:
        return False, [f'lint did not return JSON: {(out.stdout + out.stderr).strip()[:300]}']
    return bool(result.get('ok')), result.get('errors') or []


def main(paths):
    if not paths:
        print(__doc__.strip().splitlines()[2].strip())
        return 2
    print(f'upstream main {refresh()}')
    failed = 0
    for path in paths:
        ok, errors = lint(path)
        failed += not ok
        print(f"{'OK  ' if ok else 'FAIL'} {path}" + ''.join(f'\n     {e}' for e in errors))
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
