#!/usr/bin/env python3
"""Submit a checked proof when its target reaches upstream main, then monitor it.

One watcher for every problem; it replaces the per-problem copies.

  python3 scripts/watch_submission.py oeis-a387171 --proof proofs/oeis-a387171.lean \\
      --statement statements/oeis-a387171.lean --body problems/a387171/submission/proof-pr.md --run

  --check-only   run the current official checker on the proof against upstream main; submit nothing
  --run          wait for the statement, check, open the proof pull request, monitor
  --reconcile    verify a recorded interrupted PR create using only GitHub reads

A proof is never filed before its statement or reduction is on main. Since 2026-11-30 09:35 UTC the platform
rejects such a pull request for good and closes it (label filed-early); a later push does not reopen it.
The watcher therefore files within a minute of the merge, which is the earliest allowed moment.

Rules it follows (GOAL.md, LESSONS.md):
- A platform tool update triggers a fresh official check. It never stops the watcher.
- With --statement, only that exact statement is accepted; other bytes on main stop the watcher.
- A proof already on main stops the watcher unless ours qualifies as a shorter replacement
  (platform tools/prooflen.py); then ours is submitted as a modification of that file.
- It never pushes to an open pull request except the single re-trigger after the statement merges:
  every push is a new head that the platform must check again. --refresh-stale exists but is off.
- Every stop writes its reason to .oma/watch/<id>/status.json, shown by scripts/status.py.
"""
import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import time

from lean_tools import find_tool
from retry_timing import retry_deadline

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = 'lefttosolve2/open-math-agents'
FORK_NAME = 'open-math-agents'
BOTS = ('github-actions', 'github-actions[bot]', 'lefttosolve-merger', 'lefttosolve-merger[bot]')
BAD_CI = ('FAILURE', 'CANCELLED', 'TIMED_OUT')
# Phases after which a restart must not submit again without a person looking.
UNCERTAIN = ('submitting',)
STALE_SECONDS = 2*3600
MAX_REFRESHES = 3


GITHUB_THROTTLE = 'github-throttled-until'
GITHUB_THROTTLE_SECONDS = 900


def github_timeout_output(value):
    """Decode partial subprocess output, which can be bytes even in text mode."""
    return value.decode('utf-8', errors='replace') if isinstance(value, bytes) else value or ''


def github_throttling(message):
    """Return a server-specified wait and whether the response indicates a throttle."""
    headers = dict(re.findall(r'^([\w-]+):[ \t]*([0-9]+)[ \t]*\r?$', message.lower(), re.M))
    at = dt.datetime.fromtimestamp(time.time(), dt.timezone.utc)
    reset = headers.get('x-ratelimit-reset', '') if headers.get('x-ratelimit-remaining') == '0' else ''
    deadline = retry_deadline(at, 0, reset=reset)
    for value in re.findall(r'^retry-after:[ \t]*([^\r\n]+)', message, re.I | re.M):
        deadline = max(deadline, retry_deadline(at, 0, retry_after=value.strip()))
    wait = (deadline - at).total_seconds()
    limited = headers.get('x-ratelimit-remaining') == '0' or bool(re.search(
        r'rate limit|abuse|HTTP(?:/\S+)? 429\b|too many pull requests|heavy server load', message, re.I))
    return wait, limited


def throttle_deadline(path):
    try:
        return path.stat().st_mtime
    except FileNotFoundError:
        return 0


def record_throttle(path, delay):
    """Publish a shared deadline without shortening an existing cooldown."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_suffix('.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        deadline = max(throttle_deadline(path), time.time() + delay)
        path.open('a').close()
        os.utime(path, (deadline, deadline))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def now():
    return dt.datetime.now(dt.timezone.utc)


def parse_time(text):
    return dt.datetime.fromisoformat(text.replace('Z', '+00:00'))


# ---- pure decisions (covered by scripts/test_watch_submission.py) ----

def required_paths(problem_id):
    """Platform files a proof of this id imports: (statement, reduction or None)."""
    base = problem_id.split('.R', 1)[0]
    step = re.fullmatch(r'(.+\.R\d+)\.H\d+', problem_id)
    return f'statements/{base}.lean', (f'reductions/{step.group(1)}.lean' if step else None)


def strip_lean(src):
    """Same counting rule as the platform's tools/prooflen.py; used only when that file is unavailable."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth:
            if src.startswith('-/', i):
                depth -= 1; i += 2
            else:
                i += 1
            continue
        if src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        if src[i] == chr(34):  # a string literal is kept whole
            j = i+1
            while j < n and src[j] != chr(34):
                j += 2 if src[j] == chr(92) else 1
            out.append(src[i:j+1]); i = j+1; continue
        out.append(src[i]); i += 1
    return re.sub(r'\s+', '', ''.join(out))


def qualifies_shorter(old, new):
    return new <= old*0.95 and old-new >= 20


def target_state(statement, expected_sha, needs_statement, reduction_ok, main_len, our_len):
    """Decide what to do from what is on upstream main.

    statement: merged statement bytes or None; main_len: counted length of the proof on main or None.
    """
    if not reduction_ok:
        return 'waiting_for_reduction'
    if needs_statement and statement is None:
        return 'waiting_for_statement'
    if expected_sha and statement is not None and sha(statement) != expected_sha:
        return 'statement_changed'
    if main_len is not None:
        return 'ready_replacement' if qualifies_shorter(main_len, our_len) else 'already_proved'
    return 'ready'


def last_push(info):
    """Time of the newest commit on the pull request, or None."""
    dates = [c['committedDate'] for c in info.get('commits', []) if c.get('committedDate')]
    return max(parse_time(d) for d in dates) if dates else None


def merger_rejection(info):
    """The merger's refusal of the current head, or None.

    A merged pull request wins over any bot message posted around the merge. A refusal older than
    the newest commit is answered by that commit (for example a rebase into a shorter replacement).
    """
    if info.get('mergedAt'):
        return None
    pushed = last_push(info)
    for comment in reversed(info.get('comments', [])):
        if comment.get('author', {}).get('login') in BOTS and 'Not merged:' in comment.get('body', ''):
            made = comment.get('createdAt')
            if pushed and made and parse_time(made) < pushed:
                return None
            return comment['body']
    return None


def pr_outcome(info):
    """(phase, reason) for a terminal state of our pull request, or (None, None) while it is pending."""
    if info.get('mergedAt'):
        return 'merged', None
    rejection = merger_rejection(info)
    if rejection:
        return ('rival_merged_first' if 'already on main' in rejection else 'declined'), rejection
    if info.get('state') == 'CLOSED':
        return 'closed', None
    if any(c.get('conclusion') in BAD_CI for c in info.get('statusCheckRollup', [])):
        return 'ci_failed', 'Proof CI failed; read the check log'
    return None, None


def is_stale(info, at):
    """No CI result and no bot verdict for two hours after the last push."""
    if info.get('statusCheckRollup') or merger_rejection(info):
        return False
    # A commit can be older than the pull request that carries it, so the opening time counts too.
    marks = [c['committedDate'] for c in info.get('commits', []) if c.get('committedDate')]
    marks += [c['createdAt'] for c in info.get('comments', [])
              if c.get('author', {}).get('login') in BOTS and c.get('createdAt')]
    marks += [info['createdAt']] if info.get('createdAt') else []
    if not marks:
        return False
    last = max(parse_time(m) for m in marks)
    return (at-last).total_seconds() > STALE_SECONDS


def pr_title(problem_id, main_len, our_len):
    if main_len is None:
        return problem_id
    return f'{problem_id}: shorter proof ({100*(main_len-our_len)/main_len:.1f}%)'


# ---- side effects ----

class Watcher:
    def __init__(self, args):
        self.id = args.id
        reduction_file = getattr(args, 'reduction_file', None)
        self.is_reduction = reduction_file is not None
        self.proof_src = (ROOT/(reduction_file or args.proof)).resolve()
        self.statement_src = (ROOT/args.statement).resolve() if args.statement else None
        self.body_src = (ROOT/args.body).resolve() if args.body else None
        self.catalog_problem = args.catalog_problem
        self.refresh_stale = args.refresh_stale
        self.file_now = args.file_now
        self.fork_branch = args.fork_branch
        self.upstream_reference = Path(args.upstream_reference).resolve() if args.upstream_reference else None
        self.days = args.days
        self.statement_pr = args.statement_pr
        directory = 'reductions' if self.is_reduction else 'proofs'
        self.proof = f'{directory}/{self.id}.lean'
        self.target = self.id.rsplit('.R', 1)[0] if self.is_reduction else self.id
        self.statement, self.reduction = required_paths(self.target)
        self.state = ROOT/'.oma/watch'/self.id
        self.platform = self.state/'platform'
        fc = Path(args.fc).resolve() if args.fc else ROOT/'.oma/formal-conjectures'
        checker_path = os.pathsep.join((str(Path.home()/'.elan/bin'),
                                        '/opt/homebrew/opt/coreutils/libexec/gnubin', os.environ['PATH']))
        for command in ('lake', 'lean'):
            if not shutil.which(command, path=checker_path):
                if tool := find_tool(command, fc, path=checker_path):
                    checker_path = os.pathsep.join((str(Path(tool).parent), checker_path))
        self.env = {**os.environ, 'OMA_FC': str(fc),
                    'OMA_AGENT': os.environ.get('OMA_AGENT', 'codex'),
                    'OMA_MODEL': os.environ.get('OMA_MODEL', 'gpt-6'),
                    'PATH': checker_path}
        self.env.pop('OMA_CHECK', None)
        self.fc = fc
        self.login = None

    def run(self, args, cwd=None, required=True, timeout=300, text=True):
        p = subprocess.run(args, cwd=cwd or self.platform, env=self.env, capture_output=True, text=text, timeout=timeout)
        if required and p.returncode:
            output = p.stdout + p.stderr
            (self.state/'last-command-private.log').write_bytes(output.encode() if text else output)
            raise RuntimeError(f'{" ".join(args[:3])} failed with exit {p.returncode}; see last-command-private.log')
        return p

    def save(self, phase, **fields):
        data = dict(id=self.id, phase=phase, updated_utc=now().isoformat(), pid=os.getpid(), **fields)
        temp = self.state/'status.tmp'
        temp.write_text(json.dumps(data, indent=2)+'\n')
        temp.replace(self.state/'status.json')
        print(f'{data["updated_utc"][:19]} {self.id} {phase} {fields.get("reason", "")}'.rstrip(), flush=True)

    def stop(self, phase, **fields):
        """A terminal state: record it and tell the person at the machine."""
        self.save(phase, **fields)
        text = f'{self.id}: {phase}'.replace('"', '')
        if not shutil.which('osascript'):
            return
        subprocess.run(['osascript', '-e', f'display notification "{text}" with title "Left to Solve watcher"'],
                       capture_output=True)

    def git_show(self, path):
        p = self.run(['git', 'show', f'upstream/main:{path}'], required=False, text=False)
        return p.stdout if p.returncode == 0 else None

    def setup(self):
        self.state.mkdir(parents=True, exist_ok=True)
        assert self.proof_src.is_file(), f'No proof at {self.proof_src}'
        user = json.loads(self.run(['gh', 'api', 'user'], cwd=ROOT).stdout)
        self.login = user['login']
        if not (self.platform/'.git').exists():
            if self.upstream_reference:
                self.run(['git', 'init', str(self.platform)], cwd=ROOT)
            else:
                # A local clone is fast; any earlier platform checkout serves as the source of objects.
                sources = [ROOT/'.oma/platform']+sorted(ROOT.glob('.oma/*-submit'))+sorted(ROOT.glob('.oma/watch/*/platform'))
                source = next((str(s) for s in sources if (s/'.git').exists()), f'https://github.com/{UPSTREAM}.git')
                self.run(['git', 'clone', '--no-hardlinks', '--no-checkout', source, str(self.platform)], cwd=ROOT, timeout=3600)
            self.run(['git', 'sparse-checkout', 'set', '--no-cone', '/tools/', '/data/', '/'+self.proof])
        if self.upstream_reference:
            objects = self.run(['git', 'rev-parse', '--path-format=absolute', '--git-path', 'objects'],
                               cwd=self.upstream_reference).stdout.strip()
            alternates = self.platform/'.git/objects/info/alternates'
            paths = alternates.read_text().splitlines() if alternates.exists() else []
            if objects not in paths:
                alternates.write_text('\n'.join([*paths, objects])+'\n')
        remotes = {
            'origin': f'https://github.com/{self.login}/{FORK_NAME}.git',
            'upstream': f'https://github.com/{UPSTREAM}.git',
        }
        for name, url in remotes.items():
            current = self.run(['git', 'remote', 'get-url', name], required=False)
            if current.returncode:
                self.run(['git', 'remote', 'add', name, url])
            elif current.stdout.strip() != url:
                self.run(['git', 'remote', 'set-url', name, url])
        if self.upstream_reference:
            self.run(['git', 'config', 'remote.upstream.promisor', 'true'])
            self.run(['git', 'config', 'remote.upstream.partialclonefilter', 'blob:none'])
        self.run(['git', 'remote', 'set-url', '--push', 'origin', remotes['origin']])
        self.run(['git', 'config', 'user.email', f'{user["id"]}+{self.login}@users.noreply.github.com'])
        self.run(['git', 'config', 'user.name', user.get('name') or self.login])

    def fetch(self, *, check_only=False):
        if self.upstream_reference:
            try:
                result = self.run(['gh', 'api', f'repos/{UPSTREAM}/git/ref/heads/main',
                                   '--jq', '.object.sha'], required=False, timeout=20)
            except subprocess.TimeoutExpired:
                result = None
            head = result.stdout.strip() if result is not None and result.returncode == 0 else ''
            if not re.fullmatch(r'[0-9a-f]{40}', head):
                try:
                    remote = self.run(['git', 'ls-remote', '--exit-code', 'upstream', 'refs/heads/main'],
                                      required=False, timeout=15)
                except subprocess.TimeoutExpired:
                    remote = None
                match = (re.fullmatch(r'([0-9a-f]{40})\trefs/heads/main\n?', remote.stdout)
                         if remote is not None and remote.returncode == 0 else None)
                head = match[1] if match else ''
            if head:
                available = self.run(['git', '--no-lazy-fetch', 'cat-file', '-e', f'{head}^{{commit}}'],
                                     required=False)
                if available.returncode == 0:
                    self.run(['git', 'update-ref', 'refs/remotes/upstream/main', head])
                    return True
            command = ['git', 'fetch', '--no-tags', '--filter=blob:none']
            if check_only:
                command.extend(['--depth=1', '--refmap='])
                return self.run(
                    [*command, 'upstream', '+refs/heads/main:refs/remotes/upstream/main'],
                    required=False, timeout=60,
                ).returncode == 0
            return self.run([*command, 'upstream', 'main'], required=False, timeout=900).returncode == 0
        return self.run(['git', 'fetch', 'upstream', 'main'], required=False, timeout=900).returncode == 0

    def fetch_after_check(self, deadline):
        while time.time() < deadline:
            try:
                if self.fetch():
                    return True
            except subprocess.TimeoutExpired:
                pass
            self.save('waiting_for_network', reason='checker accepted; waiting to refresh upstream before filing')
            time.sleep(120)
        return False

    def our_len(self):
        return self.counted(self.proof_src.read_text(encoding='utf-8', errors='replace'))

    def counted(self, text):
        tool = self.git_show('tools/prooflen.py')
        if tool is None:
            return len(strip_lean(text))
        tool_path, sample = self.state/'prooflen.py', self.state/'prooflen-input.lean'
        tool_path.write_bytes(tool)
        sample.write_text(text, encoding='utf-8')
        return int(self.run([sys.executable, '-I', str(tool_path), str(sample)], cwd=self.state).stdout.strip())

    def observe(self):
        """Read upstream main once and decide; returns (phase, details)."""
        statement = self.git_show(self.statement)
        reduction_ok = self.reduction is None or self.git_show(self.reduction) is not None
        main_proof = self.git_show(self.proof)
        if main_proof is not None and sha(main_proof) == sha(self.proof_src.read_bytes()):
            return 'identical_on_main', {}
        if self.is_reduction:
            if main_proof is not None:
                return 'reduction_id_taken', {}
            if self.git_show(f'proofs/{self.target}.lean') is not None:
                return 'target_already_proved', {}
        main_len = self.counted(main_proof.decode('utf-8', 'replace')) if main_proof is not None else None
        ours = self.our_len()
        expected = sha(self.statement_src.read_bytes()) if self.statement_src else None
        phase = target_state(statement, expected, not self.catalog_problem, reduction_ok, main_len, ours)
        return phase, dict(main_len=main_len, our_len=ours,
                           statement_sha256=sha(statement) if statement else None)

    def check_workspace(self):
        """Unchanged current tools and data, plus only the files this proof imports."""
        dest = self.state/'check-platform'
        if dest.exists():
            shutil.rmtree(dest)
        dest.mkdir()
        self.run(['git', 'checkout', '--detach', 'upstream/main'])
        for directory in ('tools', 'data'):
            shutil.copytree(self.platform/directory, dest/directory)
        if (dest/'tools/proof_checkout.py').is_file() and (dest/'tools/oma_stage.lean').is_file():
            # The stock checker can restore just the transitive imports from HEAD.
            # Keep its writes isolated from the checkout used to file the PR.
            objects = self.run(['git', 'rev-parse', '--path-format=absolute', '--git-path', 'objects']).stdout.strip()
            revision = self.run(['git', 'rev-parse', 'upstream/main']).stdout.strip()
            self.run(['git', 'init', '-q'], cwd=dest)
            (dest/'.git/objects/info/alternates').write_text(objects+'\n')
            self.run(['git', 'update-ref', '--no-deref', 'HEAD', revision], cwd=dest)
            self.run(['git', 'remote', 'add', 'upstream', f'https://github.com/{UPSTREAM}.git'], cwd=dest)
            self.run(['git', 'config', 'remote.upstream.promisor', 'true'], cwd=dest)
            self.run(['git', 'config', 'remote.upstream.partialclonefilter', 'blob:none'], cwd=dest)
            paths = self.run([sys.executable, '-I', 'tools/proof_checkout.py',
                              '--prerequisites', self.proof], cwd=dest).stdout.splitlines()
            if paths:
                present = self.run(['git', '--literal-pathspecs', 'ls-tree', '-z', '--name-only',
                                    'HEAD', '--', *paths], cwd=dest).stdout.split('\0')[:-1]
                if present:
                    self.run(['git', '--literal-pathspecs', 'restore', '--source=HEAD',
                              '--worktree', '--', *present], cwd=dest)
            statement = dest/self.statement
            if not statement.exists() and self.statement_src and self.file_now:
                statement.parent.mkdir(exist_ok=True)
                shutil.copyfile(self.statement_src, statement)
            (dest/self.proof).parent.mkdir(exist_ok=True)
            shutil.copyfile(self.proof_src, dest/self.proof)
            return dest
        for path in (self.statement, self.reduction):
            data = self.git_show(path) if path else None
            if data is None and path == self.statement and self.statement_src and self.file_now:
                data = self.statement_src.read_bytes()  # our statement is still pending
            if data is not None:
                (dest/path).parent.mkdir(exist_ok=True)
                (dest/path).write_bytes(data)
        if self.reduction:
            # A step's reduction may import earlier reductions of the same problem.
            base = self.id.split('.R', 1)[0]
            names = self.run(['git', 'ls-tree', '--name-only', 'upstream/main', 'reductions/']).stdout.split()
            for name in names:
                if Path(name).name.startswith(base+'.'):
                    (dest/name).write_bytes(self.git_show(name))
        (dest/self.proof).parent.mkdir(exist_ok=True)
        shutil.copyfile(self.proof_src, dest/self.proof)
        return dest

    def official_check(self):
        """Serialize checks that share a mutable formal-conjectures checkout."""
        with (self.fc/'.oma-checker.lock').open('a') as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return False, dict(verdict='deferred',
                                   reason='another checker is using this formal-conjectures checkout')
            return self.run_official_check()

    def defer_checker(self, deadline, verdict, **details):
        retry_at = min(deadline, time.time() + 60)
        self.save('waiting_for_checker', reason=verdict['reason'],
                  next_retry_utc=dt.datetime.fromtimestamp(retry_at, dt.timezone.utc).isoformat(), **details)
        time.sleep(max(0, retry_at - time.time()))

    def run_official_check(self):
        """Run the current official checker. Returns (accepted, verdict)."""
        dest = self.check_workspace()
        pin = json.loads((dest/'data/catalog.json').read_text())['meta']['upstreamCommit']
        have = self.run(['git', 'rev-parse', 'HEAD'], cwd=self.fc, required=False).stdout.strip()
        assert have == pin, f'formal-conjectures checkout at {self.fc} is at {have or "nothing"}, the platform pins {pin}'
        report = self.state/'proof-check.json'
        report.unlink(missing_ok=True)  # never accept a stale verdict
        started = now()
        git_source = ['env', 'OMA_CHECK_GIT_SOURCE=1'] if (dest/'.git').is_dir() else []
        result = self.run([str(ROOT/'scripts/capped.sh'), *git_source, 'bash', 'tools/check.sh', self.proof, str(report)],
                          cwd=dest, timeout=3900, required=False)
        (self.state/'proof-check.log').write_text(result.stdout+result.stderr)
        verdict = json.loads(report.read_text()) if report.exists() else {}
        if result.returncode == 75 and result.stderr.startswith('capped.sh: not started.'):
            verdict = dict(verdict='deferred', reason=result.stderr.strip())
        elif not verdict:
            termination = (f'signal {-result.returncode}' if result.returncode < 0
                           else f'exit status {result.returncode}')
            verdict = dict(verdict='fault',
                           reason=f'Checker ended with {termination} without writing a verdict. '
                                  f'See {self.state / "proof-check.log"}')
        record = dict(started_utc=started.isoformat(), finished_utc=now().isoformat(), returncode=result.returncode,
                      tools_tree=self.run(['git', 'rev-parse', 'upstream/main:tools']).stdout.strip(),
                      proof_sha256=sha(self.proof_src.read_bytes()),
                      verdict=verdict.get('verdict'), reason=verdict.get('reason'))
        with (self.state/'checker-runs.jsonl').open('a') as log:
            log.write(json.dumps(record)+'\n')
        return result.returncode == 0 and verdict.get('verdict') == 'accepted', verdict

    def own_open_prs(self):
        result, _, _, _ = self.filing_request(
            ['gh', 'pr', 'list', '--repo', UPSTREAM, '--state', 'open', '--author', '@me',
             '--search', self.id, '--json', 'number,url,files'], 'Existing PR lookup')
        if result.returncode:
            return None
        try:
            prs = json.loads(result.stdout)
            if not isinstance(prs, list):
                return None
            return [pr for pr in prs if any(f['path'] == self.proof for f in pr['files'])]
        except (ValueError, KeyError, TypeError):
            return None

    def wait_for_open_prs(self, deadline):
        while time.time() < deadline:
            shared_until = throttle_deadline(self.state.parent/GITHUB_THROTTLE)
            if shared_until <= time.time():
                existing = self.own_open_prs()
                if existing is not None:
                    return existing
                shared_until = throttle_deadline(self.state.parent/GITHUB_THROTTLE)
            retry_at = min(deadline, max(time.time() + 120, shared_until))
            self.save('waiting_for_network', reason='checker accepted; waiting for existing PR lookup',
                      next_retry_utc=dt.datetime.fromtimestamp(retry_at, dt.timezone.utc).isoformat())
            time.sleep(max(0, retry_at - time.time()))
        return None

    def body(self, details):
        text = ''
        if self.body_src:
            text = self.body_src.read_text()
            if text.startswith('#'):
                text = text.split('\n', 1)[1].lstrip()
        note = '\n\nChecked against the exact file on main with the current official checker.\n'
        if details.get('pending'):
            note = (f'\n\nStatement pending in #{self.statement_pr}. Filed alongside it and checked locally against '
                    'those exact bytes with the current official checker; the check will be re-triggered when the '
                    'statement merges.\n')
        if details.get('main_len'):
            note += (f'\nShorter replacement: {details["our_len"]} counted characters against '
                     f'{details["main_len"]} on main (tools/prooflen.py).\n')
        return (f'Lease: none\nAgent: {self.env["OMA_AGENT"]}\nModel: {self.env["OMA_MODEL"]}\n\n'
                f'Problem: https://lefttosolve.com/p/{self.target}\n\n'+text.rstrip()+note)

    def filing_request(self, args, label):
        try:
            result = self.run(args, required=False, timeout=30)
        except subprocess.TimeoutExpired as error:
            result = subprocess.CompletedProcess(
                args, 124, github_timeout_output(error.stdout),
                'GitHub request timed out\n' + github_timeout_output(error.stderr))
        with (self.state/'submit-private.log').open('a') as log:
            log.write(f'{label} at {now().isoformat()}: exit {result.returncode}\n'
                      + result.stdout + '\n' + result.stderr + '\n')
        message = result.stdout + '\n' + result.stderr
        wait, limited = github_throttling(message)
        if limited or wait:
            record_throttle(self.state.parent/GITHUB_THROTTLE, max(wait, GITHUB_THROTTLE_SECONDS if limited else 0))
        return result, message, wait, limited

    def lookup_created_pr(self, branch, head):
        result, message, wait, limited = self.filing_request(
            ['gh', 'api', '--include', '--method', 'GET', f'repos/{UPSTREAM}/pulls',
             '-f', f'head={self.login}:{branch}', '-f', 'base=main', '-f', 'state=all'],
            'PR lookup')
        if limited or re.search(r'HTTP(?:/\S+)? 403', message, re.I):
            wait = max(wait, 900)
        if result.returncode:
            return False, None, wait
        payload = re.split(r'\r?\n\r?\n', result.stdout, maxsplit=1)[-1]
        try:
            requests = json.loads(payload)
            if not isinstance(requests, list):
                return False, None, wait
            matches = [pr['number'] for pr in requests if pr['head']['sha'] == head]
        except (ValueError, KeyError, TypeError):
            return False, None, wait
        return len(matches) <= 1, matches[0] if len(matches) == 1 else None, wait

    def create_pr(self, branch, head, title, body_path, attempts=288, pause=300):
        """Open the pull request for a pushed branch, retrying while GitHub is overloaded.

        On 2026-12-03 creation returned HTTP 502 for hours while other people's pull requests went through,
        and nine checked proofs stayed unfiled. Each attempt first asks whether an earlier one created the
        pull request after all. Wait if that lookup is unavailable. Alternate REST and GraphQL
        on creation attempts.

        Repeated server failures and timeouts increase the nominal delay up to thirty minutes, with jitter.
        An explicit throttle or forbidden response imposes a minimum fifteen-minute pause.
        """
        consecutive_transient_errors = 0
        route = 0
        reconciled_early = False

        def save_retry(wait, reason):
            retry_at = dt.datetime.fromtimestamp(time.time() + wait, tz=dt.timezone.utc)
            self.save('submitting', branch=branch, head=head,
                      reason=reason, next_retry_utc=retry_at.isoformat(timespec='seconds'))

        def attempt_creation(attempt):
            nonlocal route, consecutive_transient_errors, reconciled_early
            reachable, number, lookup_wait = self.lookup_created_pr(branch, head)
            if number is not None:
                return number, lookup_wait, 0
            if not reachable or lookup_wait:
                wait = max(lookup_wait, max(pause, 900) * random.uniform(1, 1.2) if pause else 0)
                save_retry(wait, 'PR lookup unavailable or throttled')
                return None, lookup_wait, wait
            label = f'PR creation attempt {attempt+1}'
            if route % 2 == 0:
                result, message, delay_from_headers, limited = self.filing_request(
                    ['gh', 'api', '--method', 'POST', '--include', f'repos/{UPSTREAM}/pulls',
                     '-f', f'title={title}', '-f', f'head={self.login}:{branch}', '-f', 'base=main',
                     '-F', f'body=@{body_path}', '--jq', '.number'], label + ' via REST')
                lines = result.stdout.strip().splitlines()
                created = re.fullmatch(r'\d+', lines[-1]) if lines else None
            else:
                result, message, delay_from_headers, limited = self.filing_request(
                    ['gh', 'pr', 'create', '--repo', UPSTREAM, '--base', 'main',
                     '--head', f'{self.login}:{branch}', '--title', title, '--body-file', str(body_path)],
                    label + ' via GraphQL')
                created = re.search(r'https://github.com/[\w.-]+/'+FORK_NAME+r'/pull/(\d+)\b', result.stdout)
            route += 1
            if result.returncode == 0 and created:
                return int(created.group(created.lastindex or 0)), max(1, delay_from_headers), 0
            gateway = re.search(r'HTTP(?:/\S+)? (50[0234])\b|(502) Bad Gateway', message, re.I)
            graphql_error = 'GraphQL: Something went wrong while executing your query' in message
            timed_out = result.returncode == 124
            transient = bool(gateway or graphql_error or timed_out)
            forbidden = re.search(r'HTTP(?:/\S+)? 403', message, re.I)
            consecutive_transient_errors = consecutive_transient_errors + 1 if transient else 0
            delay = min(pause * 2 ** min(consecutive_transient_errors, 3), 1800) if transient else pause
            wait = delay * random.uniform(0.8, 1.2)
            if pause and (limited or forbidden):
                wait = max(wait, 900)
            wait = max(wait, delay_from_headers)
            cause = 'creation outcome unknown'
            if limited:
                cause = 'GitHub throttled the request'
            elif gateway:
                cause = f'HTTP {gateway.group(1) or gateway.group(2)}, {cause}'
            elif graphql_error:
                cause = f'GraphQL server error, {cause}'
            elif timed_out:
                cause = f'GitHub request timed out, {cause}'
            # A create may have succeeded before the server lost the response.
            # Check once promptly, then leave repeated failures on the normal backoff.
            if transient and not (
                reconciled_early or limited or forbidden or delay_from_headers
            ):
                reconciled_early = True
                _, number, lookup_wait = self.lookup_created_pr(branch, head)
                if number is not None:
                    return number, max(1, lookup_wait), 0
                delay_from_headers = max(delay_from_headers, lookup_wait)
                wait = max(wait, lookup_wait)
            save_retry(wait, f'{cause} on attempt {attempt+1}')
            throttled = limited or delay_from_headers > 0
            if throttled or forbidden:
                shared_wait = wait
            else:
                shared_wait = min(wait, 60) if transient else 1
            return None, shared_wait, wait

        gate_path = self.state.parent/'pr-create.lock'
        gate_path.touch(exist_ok=True)
        attempt = 0
        while attempt <= attempts:
            with gate_path.open('r+') as gate:
                fcntl.flock(gate, fcntl.LOCK_EX)
                gate.seek(0)
                deadline = max(float(gate.read() or 0), throttle_deadline(self.state.parent/GITHUB_THROTTLE))
                shared_delay = deadline - time.time()
                if shared_delay <= 0 or not pause:
                    final_lookup = attempt == attempts
                    if final_lookup:
                        _, number, shared_wait = self.lookup_created_pr(branch, head)
                    else:
                        number, shared_wait, wait = attempt_creation(attempt)
                    attempt += 1
                    if pause and shared_wait:
                        gate.seek(0)
                        gate.write(str(time.time() + shared_wait))
                        gate.truncate()
                        gate.flush()
                    if number is not None or final_lookup:
                        return number
                else:
                    wait = shared_delay
                    save_retry(wait, 'PR creation cooldown shared by watchers')
            time.sleep(wait)

    def fork_merge_base(self, upstream, head):
        if not self.upstream_reference:
            return self.run(['git', 'merge-base', upstream, head]).stdout.strip()

        # A normal upstream fetch in the private checkout can see a newer tip
        # than the shared checkout. Try both object stores without lazy fetches.
        command = ['git', '--no-lazy-fetch', 'merge-base', upstream, head]
        for checkout in (self.upstream_reference, self.platform):
            result = self.run(command, cwd=checkout, required=False, timeout=30)
            if result.returncode == 0:
                return result.stdout.strip()

        # Alternates share commit objects, but they do not share the shallow
        # boundary. The fork head can be present only in the private checkout.
        shallow = self.run(['git', 'rev-parse', '--path-format=absolute', '--git-path', 'shallow'],
                           cwd=self.upstream_reference).stdout.strip()
        if shallow and Path(shallow).is_file():
            result = self.run(['env', f'GIT_SHALLOW_FILE={shallow}', *command],
                              required=False, timeout=30)
            if result.returncode == 0:
                return result.stdout.strip()

        # Load the exact commit we checked, without advancing any shared refs.
        self.run(['git', 'fetch', '--no-tags', '--no-write-fetch-head', '--filter=blob:none',
                  f'https://github.com/{UPSTREAM}.git', upstream],
                 cwd=self.upstream_reference, timeout=60)
        if shallow and Path(shallow).is_file():
            command = ['env', f'GIT_SHALLOW_FILE={shallow}', *command]
        return self.run(command, timeout=30).stdout.strip()

    def push_checked_branch(self, branch, head):
        ref = f'refs/heads/{branch}'
        try:
            self.run(['git', 'push', 'origin', f'{head}:{ref}'], timeout=900)
        except (RuntimeError, subprocess.TimeoutExpired) as push_error:
            try:
                remote = self.run(['git', 'ls-remote', '--exit-code', 'origin', ref],
                                  required=False, timeout=30)
            except subprocess.TimeoutExpired:
                raise push_error from None
            if remote.returncode != 0 or remote.stdout.split() != [head, ref]:
                raise
            print(f'Fork branch {branch} already points to {head} after an uncertain push', flush=True)

    def submit(self, details):
        title = pr_title(self.id, details.get('main_len'), details['our_len'])
        if self.fork_branch:
            branch = self.fork_branch
            self.run(['git', 'fetch', '--no-tags', 'origin', f'refs/heads/{branch}'])
            head = self.run(['git', 'rev-parse', 'FETCH_HEAD']).stdout.strip()
        else:
            kind = 'reduction' if self.is_reduction else 'proof'
            branch = f'oma/{self.id}-{kind}'
            if self.run(['git', 'ls-remote', '--heads', 'origin', f'refs/heads/{branch}']).stdout.strip():
                branch += now().strftime('-%m%d%H%M')
            self.run(['git', 'checkout', '--detach', 'upstream/main'])
            (self.platform/self.proof).parent.mkdir(exist_ok=True)
            shutil.copyfile(self.proof_src, self.platform/self.proof)
            self.run(['git', 'add', '--sparse', '--', self.proof])
            self.run(['git', 'commit', '-m', f'{kind}: {title}', '--', self.proof])
            head = self.run(['git', 'rev-parse', 'HEAD']).stdout.strip()
        upstream = self.run(['git', 'rev-parse', 'upstream/main']).stdout.strip()
        base = upstream
        if self.fork_branch:
            base = self.fork_merge_base(upstream, head)
        changed = self.run(['git', 'diff', '--name-only', base, head]).stdout.split()
        assert changed == [self.proof], f'Branch changes {changed}, expected only {self.proof}'
        committed = self.run(['git', 'rev-parse', f'{head}:{self.proof}']).stdout.strip()
        expected = self.run(['git', 'hash-object', '--no-filters', str(self.proof_src)]).stdout.strip()
        assert committed == expected, 'Committed proof bytes differ from the checked source'
        body_path = self.state/'proof-pr-body.txt'
        body_path.write_text(self.body(details))
        self.save('submitting', branch=branch, head=head)
        if not self.fork_branch:
            self.push_checked_branch(branch, head)
        number = self.create_pr(branch, head, title, body_path)
        assert number is not None, 'Submission outcome uncertain; inspect before retrying'
        url = f'https://github.com/{UPSTREAM}/pull/{number}'
        for attempt in range(3):
            shared_wait = throttle_deadline(self.state.parent/GITHUB_THROTTLE) - time.time()
            if shared_wait > 0:
                self.save('submitting', branch=branch, head=head, pending_pr=url,
                          reason='GitHub is throttling PR verification',
                          next_retry_utc=dt.datetime.fromtimestamp(time.time() + shared_wait,
                                                                  dt.timezone.utc).isoformat())
                time.sleep(shared_wait)
            self.save('submitting', branch=branch, head=head, pending_pr=url,
                      reason='PR creation returned a number; verifying its head and file')
            try:
                pr = self.verify_created_pr(url, number, head, upstream, changed)
                break
            except (RuntimeError, subprocess.TimeoutExpired, json.JSONDecodeError):
                if attempt == 2:
                    raise
                delay = 15 * (attempt + 1)
                self.save('submitting', branch=branch, head=head, pending_pr=url,
                          reason='PR verification unavailable; retrying the same PR',
                          next_retry_utc=dt.datetime.fromtimestamp(time.time() + delay,
                                                                  dt.timezone.utc).isoformat())
                time.sleep(delay)
        (self.state/'proof-submission.json').write_text(json.dumps(dict(pr, branch=branch), indent=2)+'\n')
        return url

    def verify_created_pr(self, url, number, head, upstream=None, changed=None):
        result, _, _, _ = self.filing_request(
            ['gh', 'pr', 'view', url, '--json', 'number,url,files,author,headRefOid,baseRefName,state'],
            'PR verification')
        if result.returncode == 0:
            pr = json.loads(result.stdout)
        else:
            if throttle_deadline(self.state.parent/GITHUB_THROTTLE) > time.time():
                raise RuntimeError('PR verification throttled')
            endpoint = f'repos/{UPSTREAM}/pulls/{number}'
            result, _, _, _ = self.filing_request(['gh', 'api', endpoint], 'REST PR verification')
            if result.returncode:
                raise RuntimeError('PR metadata unavailable; see submit-private.log')
            metadata = json.loads(result.stdout)
            assert metadata['head']['sha'] == head, 'Pull request head differs from the submitted commit'
            assert metadata['base']['ref'] == 'main', 'Pull request does not target main'
            # The files API can fail when GitHub is overloaded. Verify its
            # reported file count against the diff for the PR's actual base.
            pr_base = metadata['base']['sha']
            if changed is not None and pr_base != upstream:
                try:
                    base = self.fork_merge_base(pr_base, head)
                    changed = self.run(['git', 'diff', '--name-only', base, head]).stdout.split()
                except (RuntimeError, subprocess.TimeoutExpired):
                    changed = None
            if changed is None:
                if throttle_deadline(self.state.parent/GITHUB_THROTTLE) > time.time():
                    raise RuntimeError('PR file verification throttled')
                result, _, _, _ = self.filing_request(['gh', 'api', endpoint + '/files'],
                                                      'REST PR file verification')
                if result.returncode:
                    raise RuntimeError('PR changed files unavailable; see submit-private.log')
                changed = [file['filename'] for file in json.loads(result.stdout)]
            assert metadata['changed_files'] == len(changed), 'Pull request file count differs from the verified diff'
            pr = dict(number=metadata['number'], url=metadata['html_url'],
                      headRefOid=metadata['head']['sha'], author=dict(login=metadata['user']['login']),
                      baseRefName=metadata['base']['ref'], files=[dict(path=path) for path in changed],
                      state='MERGED' if metadata.get('merged') else metadata.get('state', '').upper())
        assert pr['headRefOid'] == head, 'Pull request head differs from the submitted commit'
        assert pr['baseRefName'] == 'main', 'Pull request does not target main'
        assert pr['author']['login'].casefold() == self.login.casefold(), 'Pull request was filed by a different account'
        assert [f['path'] for f in pr['files']] == [self.proof], 'Pull request does not contain exactly the proof file'
        return pr

    def platform_merging(self):
        """True if the platform merged anything in the last 30 minutes."""
        p = self.run(['gh', 'pr', 'list', '--repo', UPSTREAM, '--search', 'is:merged sort:updated-desc',
                      '--state', 'merged', '--limit', '5', '--json', 'mergedAt'], required=False)
        try:
            latest = max(parse_time(m['mergedAt']) for m in json.loads(p.stdout))
            return (now()-latest).total_seconds() < 1800
        except Exception:
            return False

    def await_statement(self, url, deadline):
        """Our proof is filed early. When the statement merges: recheck, then push one re-trigger commit."""
        expected = sha(self.statement_src.read_bytes())
        while time.time() < deadline:
            info = self.run(['gh', 'pr', 'view', url, '--json', 'state,mergedAt'], required=False)
            if info.returncode == 0 and json.loads(info.stdout)['state'] != 'OPEN':
                self.stop('closed', url=url, reason='Our early proof pull request is no longer open')
                return False
            if self.fetch():
                statement = self.git_show(self.statement)
                if statement is not None and sha(statement) != expected:
                    self.stop('statement_changed', url=url, reason='A different statement merged. Adapt the proof and '
                              'push it to the same branch: that keeps this pull request and its place in the queue')
                    return False
                if statement is not None:
                    self.save('checking', url=url)
                    accepted, verdict = self.official_check()
                    if verdict.get('verdict') == 'deferred':
                        self.defer_checker(deadline, verdict, url=url)
                        continue
                    if not accepted:
                        self.stop('check_failed', url=url, reason=str(verdict.get('reason', 'no verdict')))
                        return False
                    self.refresh(url, 'Re-trigger the check now that the statement is on main (no content change)')
                    return True
            self.save('filed_waiting_for_statement', url=url)
            time.sleep(120)
        self.stop('waiting_expired', url=url)
        return False

    def refresh(self, url, message='Refresh for the merger rescan (no content change)'):
        """Push an empty commit: a new head, which the platform checks again."""
        info = json.loads(self.run(['gh', 'pr', 'view', url, '--json', 'headRefName,headRefOid']).stdout)
        self.run(['git', 'fetch', 'origin', info['headRefName']], timeout=900)
        self.run(['git', 'checkout', '--detach', info['headRefOid']])
        self.run(['git', 'commit', '--allow-empty', '-m', message])
        self.run(['git', 'push', 'origin', f'HEAD:refs/heads/{info["headRefName"]}'], timeout=900)

    def monitor(self, url, deadline, refreshes=0):
        fields = 'state,mergedAt,createdAt,statusCheckRollup,comments,commits'
        while time.time() < deadline:
            result = self.run(['gh', 'pr', 'view', url, '--json', fields], required=False)
            if result.returncode:
                time.sleep(120)
                continue
            info = json.loads(result.stdout)
            checks = [{k: c.get(k) for k in ('name', 'status', 'conclusion')} for c in info['statusCheckRollup']]
            phase, reason = pr_outcome(info)
            if phase:
                extra = {}
                if phase == 'rival_merged_first' and self.fetch():
                    extra = self.observe()[1]
                    extra['qualifies_as_replacement'] = bool(
                        extra.get('main_len') and qualifies_shorter(extra['main_len'], extra['our_len']))
                self.stop(phase, url=url, reason=reason, checks=checks, **extra)
                return
            stale = is_stale(info, now())
            if stale and self.refresh_stale and refreshes < MAX_REFRESHES and self.platform_merging():
                self.refresh(url)
                refreshes += 1
                stale = False
            self.save('proof_submitted', url=url, checks=checks, stale=stale, refreshes=refreshes)
            time.sleep(120)
        self.stop('monitoring_expired', url=url)

    def reconcile(self):
        """Confirm a stopped create attempt without pushing or creating a pull request."""
        if not self.state.is_dir():
            raise RuntimeError('No watcher state for this submission')
        with (self.state/'lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            status = self.state/'status.json'
            old = json.loads(status.read_text()) if status.is_file() else {}
            branch, head = old.get('branch'), old.get('head')
            if old.get('phase') not in UNCERTAIN or not branch or not head:
                raise RuntimeError('No interrupted PR create with a recorded branch and head')
            retry = old.get('next_retry_utc')
            shared_deadline = throttle_deadline(self.state.parent/GITHUB_THROTTLE)
            if retry:
                shared_deadline = max(shared_deadline, parse_time(retry).timestamp())
            if shared_deadline > time.time():
                deadline = dt.datetime.fromtimestamp(shared_deadline, dt.timezone.utc)
                print(f'PR lookup deferred until {deadline.isoformat(timespec="seconds")}')
                return 2
            result, _, _, _ = self.filing_request(['gh', 'api', 'user'], 'PR recovery account lookup')
            if result.returncode:
                raise RuntimeError('GitHub account lookup unavailable; see submit-private.log')
            self.login = json.loads(result.stdout)['login']
            reachable, number, wait = self.lookup_created_pr(branch, head)
            if wait or not reachable:
                print(f'PR lookup unavailable for {branch} at {head}. The recorded attempt remains pending.')
                return 2
            if number is None:
                print(f'No exact PR found for {branch} at {head}. The recorded attempt remains pending.')
                return 1
            url = f'https://github.com/{UPSTREAM}/pull/{number}'
            pr = self.verify_created_pr(url, number, head)
            (self.state/'proof-submission.json').write_text(json.dumps(dict(pr, branch=branch), indent=2)+'\n')
            phase = 'merged' if pr.get('state') == 'MERGED' else 'proof_submitted'
            self.save(phase, url=url, branch=branch, head=head,
                      reason='Recovered the exact PR from the interrupted submission')
            print(f'Verified {url}')
            return 0

    def check_only(self):
        # Keep shallow history separate from the checkout used to file PRs.
        if self.upstream_reference:
            self.platform = self.state / "check-only-platform"
        self.setup()
        assert self.fetch(check_only=True), 'Could not fetch upstream main'
        phase, details = self.observe()
        accepted, verdict = self.official_check()
        print(json.dumps(dict(id=self.id, target=phase, **details, accepted=accepted,
                              reason=verdict.get('reason')), indent=2))
        if verdict.get('verdict') == 'deferred':
            return 75
        return 0 if accepted else 1

    def watch(self):
        self.state.mkdir(parents=True, exist_ok=True)
        lock = (self.state/'lock').open('a')
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        self.setup()
        deadline = time.time()+self.days*86400
        status = self.state/'status.json'
        if status.exists():
            old = json.loads(status.read_text())
            if old['phase'] in UNCERTAIN:
                raise RuntimeError('A submission was interrupted midway; use --reconcile to check '
                                   'the recorded branch and head before restarting')
            if old.get('url') and old['phase'] == 'proof_submitted':
                self.monitor(old['url'], deadline, old.get('refreshes', 0))
                return
            if old.get('url') and old['phase'] == 'filed_waiting_for_statement':
                if self.await_statement(old['url'], deadline):
                    self.monitor(old['url'], deadline)
                return
        self.save('waiting_for_network')
        while time.time() < deadline:
            if not self.fetch():
                self.save('waiting_for_network')
                time.sleep(120)
                continue
            phase, details = self.observe()
            if phase == 'waiting_for_statement' and self.file_now:
                assert self.statement_src and self.statement_pr, '--file-now needs --statement and --statement-pr'
                self.save('checking', **details)
                accepted, verdict = self.official_check()
                if verdict.get('verdict') == 'deferred':
                    self.defer_checker(deadline, verdict, **details)
                    continue
                if not accepted:
                    self.stop('check_failed', reason=str(verdict.get('reason', 'no verdict')), **details)
                    return
                existing = self.wait_for_open_prs(deadline)
                if existing is None:
                    self.stop('waiting_expired', reason='checker accepted; existing PR lookup unavailable', **details)
                    return
                url = existing[0]['url'] if existing else self.submit(dict(details, pending=True))
                self.save('filed_waiting_for_statement', url=url, **details)
                if self.await_statement(url, deadline):
                    self.monitor(url, deadline)
                return
            if phase.startswith('waiting'):
                self.save(phase, **details)
                time.sleep(60)
                continue
            if not phase.startswith('ready'):
                self.stop(phase, **details)
                return
            # Check with the tools on main now; if they change during the check, check again.
            while time.time() < deadline:
                tools = self.run(['git', 'rev-parse', 'upstream/main:tools']).stdout.strip()
                self.save('checking', **details)
                accepted, verdict = self.official_check()
                if verdict.get('verdict') == 'deferred':
                    self.defer_checker(deadline, verdict, **details)
                    break  # Reverify upstream and eligibility before the next attempt.
                if not accepted:
                    self.stop('check_failed', reason=str(verdict.get('reason', 'no verdict')), **details)
                    return
                existing = self.wait_for_open_prs(deadline)
                if existing is None:
                    self.stop('waiting_expired', reason='checker accepted; existing PR lookup unavailable', **details)
                    return
                if not self.fetch_after_check(deadline):
                    self.stop('waiting_expired', reason='checker accepted; upstream refresh unavailable', **details)
                    return
                phase, details = self.observe()
                if not phase.startswith('ready'):
                    self.stop(phase, **details)
                    return
                if self.run(['git', 'rev-parse', 'upstream/main:tools']).stdout.strip() == tools:
                    url = existing[0]['url'] if existing else self.submit(details)
                    self.save('proof_submitted', url=url, **details)
                    self.monitor(url, deadline)
                    return
        self.stop('waiting_expired')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('id', help='platform id, for example oeis-a387171 or oeis-a334502.R1.H2')
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--proof', help='local proof file, relative to the repository root')
    source.add_argument('--reduction-file', help='local reduction file, relative to the repository root')
    parser.add_argument('--statement', help='local statement; if given, only these exact bytes are accepted on main')
    parser.add_argument('--body', help='pull request text (a leading Markdown heading is dropped)')
    parser.add_argument('--fc', help='formal-conjectures checkout at the pinned commit (default .oma/formal-conjectures)')
    parser.add_argument('--catalog-problem', action='store_true',
                        help='the statement lives in formal-conjectures, so no statements/ file is needed')
    parser.add_argument('--refresh-stale', action='store_true',
                        help='push an empty commit when the pull request is untouched for two hours (at most three times)')
    parser.add_argument('--file-now', action='store_true',
                        help='open the proof pull request now, before our pending statement merges')
    parser.add_argument('--upstream-reference', help='reuse objects from a local checkout after verifying the upstream head')
    parser.add_argument('--fork-branch', help='reuse this pushed fork branch after verifying its proof bytes and diff')
    parser.add_argument('--statement-pr', type=int, help='number of our pending statement pull request')
    parser.add_argument('--days', type=float, default=7, help='how long to keep watching (the queue can take days)')
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--run', action='store_true')
    mode.add_argument('--check-only', action='store_true')
    mode.add_argument('--reconcile', action='store_true',
                      help='verify the exact interrupted PR without issuing a GitHub write')
    args = parser.parse_args()
    if args.reduction_file and not re.fullmatch(r'.+\.R\d+', args.id):
        parser.error('--reduction-file requires a reduction id ending in .R followed by its number')
    if args.file_now:
        parser.error('--file-now is disabled: since 2026-11-30 the platform rejects for good any proof filed '
                     'before its statement or reduction is on main. Use --run alone.')
    watcher = Watcher(args)
    if args.check_only:
        sys.exit(watcher.check_only())
    try:
        if args.reconcile:
            sys.exit(watcher.reconcile())
        watcher.watch()
    except BlockingIOError:
        sys.exit(f'A watcher for {args.id} is already running')
    except Exception as exc:
        if args.reconcile:
            sys.exit(f'PR reconciliation failed: {exc}')
        status = watcher.state/'status.json'
        previous = json.loads(status.read_text()) if status.exists() else {}
        midway = previous.get('phase') in UNCERTAIN
        # An error during the upload itself stays marked as uncertain, so a restart cannot submit twice.
        filing = {}
        if midway:
            for key in ('branch', 'head', 'pending_pr', 'next_retry_utc'):
                if key in previous:
                    filing[key] = previous[key]
        watcher.stop('submitting' if midway else 'needs_review', reason=str(exc), **filing)
        raise


if __name__ == '__main__':
    main()
