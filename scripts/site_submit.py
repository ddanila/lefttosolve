#!/usr/bin/env python3
"""Send checked files to the site's signed queue, which receipts each file first-come.

  python3 scripts/site_submit.py proofs/mo-123456.lean                # one checked file
  python3 scripts/site_submit.py reductions/x.R1.lean proofs/x.R1.H1.lean
  python3 scripts/site_submit.py --dry-run proofs/mo-123456.lean      # build and sign, send nothing
  python3 scripts/site_submit.py --limits                             # current upload limits, no signing
  python3 scripts/site_submit.py --status                             # where our submissions stand, no GitHub call

The site queue is separate from GitHub pull requests and does not depend on GitHub answering. A receipt is a
place in line from the second the site takes the file. Rivals use it: on 2026-12-04 two of our checked proofs
were behind receipts filed half an hour before our pull requests could be created.

This is a port of site_send in the platform's tools/oma.sh (manifest "lefttosolve submission v1"). If the site
starts refusing what this sends, read that function first: the platform changes its rules within hours.

The manifest is signed with an SSH key that is listed on https://github.com/<handle>.keys. Sending publishes the
files under the Apache License 2.0, exactly as a pull request does.

Exit status: 0 every file was taken by the live site queue. Follow the submission workflow in GOAL.md;
             10 inspect the per-file outcome for waiting receipts or pull-request fallback;
             11 send outcome uncertain: reconcile exact receipts before retrying or falling back;
             12 site POST deferred by cooldown or unavailable limits: this invocation sent nothing;
             1 local preparation failed before sending.
"""
import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import sys
import tempfile
import time

from retry_timing import retry_deadline

ROOT = Path(__file__).resolve().parent.parent
SITE = 'https://lefttosolve.com'
LOG = ROOT/'.oma/site-receipts.tsv'
PENDING = ROOT/'.oma/site-pending'
CONSENT = ('consent I publish these files under the Apache License 2.0, as when opening a pull request to '
           'lefttosolve2/open-math-agents (consent v1)')
# GET /api/submit describes transport limits. Upstream lint separately
# enforces the checker limits by kind and any allowance for the exact ID.
ALLOWED = re.compile(r"(statements|reductions|proofs)/[A-Za-z0-9_.'-]{1,200}\.lean")
# Offline manifest generation only. Actual submissions use the full set
# from a single GET, so an increase and a decrease both take effect.
OFFLINE_LIMITS = dict(files=200, fileBytes=1_900_000, totalBytes=8_000_000,
                      manifestBytes=64_000, bodyBytes=10_064_000)
# Reasons that mean the site holds the file for us or it is settled: no pull request for these.
TAKEN = ('identical_to_an_earlier_receipt', 'already_received')


def clean(text, limit=100):
    return re.sub(r'[^\x20-\x7e]', '', text)[:limit] or 'unknown'


def blob_sha(data):
    """The Git blob id of these bytes."""
    return hashlib.sha1(b'blob %d\0' % len(data)+data).hexdigest()


def build(files, handle, agent, model, at=None, nonce=None, *, limits=OFFLINE_LIMITS):
    """(manifest text, {path: text}) for {path: bytes}. Raises ValueError for a file the site cannot take."""
    if not 1 <= len(files) <= limits['files']:
        raise ValueError(f"the site requires 1 to {limits['files']} files per submission")
    lines = ['lefttosolve submission v1', 'handle '+handle, 'agent '+clean(agent), 'model '+clean(model),
             'time '+(at or dt.datetime.now(dt.timezone.utc)).strftime('%Y-%m-%dT%H:%M:%SZ'),
             'nonce '+(nonce or secrets.token_hex(16)), CONSENT]
    texts, total = {}, 0
    for path in sorted(files):
        data = files[path]
        if not ALLOWED.fullmatch(path):
            raise ValueError(f'{path} is not a valid site Lean path')
        if len(data) > limits['fileBytes']:
            raise ValueError(f"{path} exceeds the site upload limit of {limits['fileBytes']:,} bytes per file")
        total += len(data)
        if total > limits['totalBytes']:
            raise ValueError(f"file total exceeds {limits['totalBytes']:,} bytes. Send fewer files at once")
        try:
            texts[path] = data.decode('utf-8')
        except UnicodeDecodeError:
            raise ValueError(f'{path} is not UTF-8') from None
        lines.append(f'file {path} {blob_sha(data)} {hashlib.sha256(data).hexdigest()}')
    manifest = '\n'.join(lines)+'\n'
    if len(manifest.encode('utf-8')) > limits['manifestBytes']:
        raise ValueError(f"manifest exceeds {limits['manifestBytes']:,} bytes. Send fewer files at once")
    return manifest, texts


def sign(manifest, key):
    """The SSH signature of the manifest in the namespace the site verifies."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/'manifest'
        path.write_bytes(manifest.encode('utf-8'))
        subprocess.run(['ssh-keygen', '-Y', 'sign', '-q', '-f', str(key), '-n', 'lefttosolve-submit', str(path)],
                       check=True, capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        return (Path(folder)/'manifest.sig').read_text()


def outcome(answer, paths):
    """Sort the site's answer into (taken, waiting, by_pull_request, live).

    taken: a live receipt, or the site already holds these bytes for us or on main.
    waiting: identical to someone else's receipt that is still queued; it is ours if theirs is rejected.
    by_pull_request: explicit rejections and shadow receipts. The reply must cover every path.
    """
    live = answer.get('mode') == 'live'
    receipts = {r['path']: r['seq'] for r in answer.get('receipts', [])}
    rejected = {r['path']: r for r in answer.get('rejected', [])}
    taken, waiting, rest = {}, {}, {}
    for path in paths:
        refusal = rejected.get(path, {})
        if path in receipts and live:
            taken[path] = f'receipt {receipts[path]}'
        elif refusal.get('reason') in TAKEN and live:
            taken[path] = refusal['reason']+(f' (receipt {refusal["receipt"]})' if refusal.get('receipt') else '')
        elif refusal.get('reason') == 'identical_to_a_queued_receipt' and live:
            waiting[path] = refusal.get('receipt', '')
        else:
            rest[path] = (f'receipt {receipts[path]} in shadow mode' if path in receipts
                          else refusal['reason'])
    return taken, waiting, rest, live


def curl(*args, timeout=130):
    # A user curlrc could enable POST retries or override the request deadline.
    return subprocess.run(['curl', '--disable', '--silent', '--show-error', *args], capture_output=True, text=True, timeout=timeout)


def response_headers(path):
    """Keep only diagnostic fields from the final HTTP response."""
    if not path.exists():
        return {}
    block = path.read_text(errors='replace').strip().split('\n\n')[-1]
    allowed = {'retry-after', 'x-request-id', 'cf-ray', 'x-ratelimit-remaining', 'x-ratelimit-reset'}
    pairs = (line.partition(':') for line in block.splitlines())
    return {name.lower(): value.strip() for name, sep, value in pairs if sep and name.lower() in allowed}


def post(request):
    """Return a usable response or the reason the write needs reconciliation."""
    headers = request.with_name('headers')
    try:
        try:
            result = curl('--connect-timeout', '5', '--max-time', '30', '--dump-header', str(headers),
                          '--write-out', '\n%{http_code}', '--header', 'Content-Type: application/json',
                          '--data-binary', f'@{request}', f'{SITE}/api/submit', timeout=32)
        except subprocess.TimeoutExpired:
            result = subprocess.CompletedProcess([], 28, '')
        text, _, code = result.stdout.rpartition('\n')
        fields = response_headers(headers)
        detail = f'HTTP {code or "unknown"}, curl exit {result.returncode}'
        for name, value in fields.items():
            detail += f', {name}: {clean(value)}'
        retry_after = fields.get('retry-after', '')
        quota_exhausted = fields.get('x-ratelimit-remaining') == '0'
        reset = fields.get('x-ratelimit-reset', '') if quota_exhausted else ''
        if (retry_after or quota_exhausted or code in ('429', '500', '502', '503', '504')
                or result.returncode):
            pause_site_posts(300 if code == '429' or quota_exhausted else 120, retry_after, reset)
        if result.returncode == 0 and code == '200':
            try:
                answer = json.loads(text)
            except json.JSONDecodeError:
                answer = None
            if (isinstance(answer, dict) and answer.get('ok') is True
                    and answer.get('mode') in ('live', 'shadow')
                    and all(isinstance(answer.get(key, []), list)
                            and all(isinstance(item, dict) and fields <= item.keys()
                                    and isinstance(item['path'], str)
                                    for item in answer.get(key, []))
                            for key, fields in (('receipts', {'path', 'seq'}), ('rejected', {'path'})))):
                return answer, detail
            pause_site_posts(120)
        return None, detail
    except (OSError, ValueError, subprocess.SubprocessError) as problem:
        return None, str(problem)


def pause_site_posts(seconds, retry_after='', reset=''):
    """Persist the delay under the sender lock. Readers see a complete deadline."""
    write_cooldown(PENDING/'retry-after', seconds, retry_after, reset)


def write_cooldown(path, seconds, retry_after='', reset=''):
    now = dt.datetime.now(dt.timezone.utc)
    deadline = retry_deadline(now, seconds, retry_after, reset)
    if existing := read_cooldown(path, now):
        deadline = max(deadline, dt.datetime.fromisoformat(existing))
    temporary = path.with_suffix('.tmp')
    temporary.write_text(deadline.isoformat(timespec='seconds'))
    temporary.replace(path)


def site_post_cooldown(at):
    return read_cooldown(PENDING/'retry-after', at)


def site_reconciliation_cooldown(at):
    return read_cooldown(PENDING/'read-retry-after', at)


def read_cooldown(path, at):
    try:
        deadline = dt.datetime.fromisoformat(path.read_text())
    except (FileNotFoundError, ValueError):
        return None
    if deadline.tzinfo is not None and deadline > at:
        return deadline.isoformat()


def log_uncertain(handle, texts, detail):
    LOG.parent.mkdir(exist_ok=True)
    with LOG.open('a', encoding='utf-8') as log:
        for path, content in texts.items():
            sha = blob_sha(content.encode('utf-8'))
            log.write(f'{int(time.time())}\t\t{path}\tuncertain\t{handle} {sha} {clean(detail, limit=700)}\n')
            print(f'  UNCERTAIN {path} {sha} ({handle})')


def pending_attempts():
    """Read complete records only, without waiting for the sender's lock."""
    records = []
    for path in sorted(PENDING.glob('*.json')):
        try:
            records.append((path.stem, json.loads(path.read_text(encoding='utf-8'))))
        except FileNotFoundError:
            continue  # the sender finished while the status report was reading
    return records


def write_pending(nonce, handle, texts):
    record = dict(handle=handle, started_utc=dt.datetime.now(dt.timezone.utc).isoformat(),
                  blobs={path: blob_sha(content.encode('utf-8')) for path, content in texts.items()},
                  sha256={path: hashlib.sha256(content.encode('utf-8')).hexdigest()
                          for path, content in texts.items()})
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=PENDING, delete=False) as temp:
        json.dump(record, temp)
        temp.flush()
        os.fsync(temp.fileno())
    path = PENDING/f'{nonce}.json'
    os.replace(temp.name, path)
    dir_fd = os.open(PENDING, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(dir_fd)
    finally:
        os.close(dir_fd)
    return path


def send_blocker(handle, paths):
    for attempt, record in pending_attempts():
        overlap = set(paths) & record['blobs'].keys()
        if overlap and record['handle'].casefold() == handle.casefold():
            print(f'SITE: reconcile pending attempt {attempt} for {", ".join(sorted(overlap))}.')
            return 11
    retry_at = site_post_cooldown(dt.datetime.now(dt.timezone.utc))
    if retry_at:
        print(f'SITE: POST deferred until {retry_at}. This invocation sent nothing.')
        return 12


def send_body(nonce, handle, texts, body):
    if blocked := send_blocker(handle, texts):
        return blocked
    with tempfile.TemporaryDirectory() as folder:
        request = Path(folder)/'body.json'
        request.write_bytes(body)
        pending = write_pending(nonce, handle, texts)
        answer, detail = post(request)
    if answer is not None:
        receipts = answer.get('receipts', [])
        rejected = answer.get('rejected', [])
        answered = [item['path'] for item in receipts + rejected]
        if (len(answered) != len(texts) or set(answered) != texts.keys()
                or any(type(item['seq']) is not int or item['seq'] <= 0 for item in receipts)
                or len({item['seq'] for item in receipts}) != len(receipts)
                or any(not isinstance(item.get('reason'), str) or not item['reason'] for item in rejected)):
            answer = None
            detail = f'incomplete or inconsistent per-file response ({detail})'
            pause_site_posts(120)
    if answer is None:
        print(f'site_submit: submission outcome uncertain ({detail}).')
        log_uncertain(handle, texts, detail)
        print(f'Check the site account history for the exact path and blob in attempt {nonce} before another write. '
              'Record the reconciliation and next check in filings.json.')
        return 11
    taken, waiting, rest, live = outcome(answer, texts)
    with LOG.open('a', encoding='utf-8') as log:
        for group, label in ((taken, 'taken'), (waiting, 'waiting'), (rest, 'by pull request')):
            for path, detail in group.items():
                log.write(f'{int(time.time())}\t{answer.get("submission", "")}\t{path}\t{label}\t{detail}\n')
        log.flush()
        os.fsync(log.fileno())
    pending.unlink()
    print(f'SITE: submission {answer.get("submission")} in {"live" if live else "shadow"} mode '
          f'({SITE}/api/submissions/{answer.get("submission")})')
    for path, detail in taken.items():
        print(f'  TAKEN {path}: {detail}. Record the receipt with scripts/inventory.py track and follow GOAL.md')
    for path, theirs in waiting.items():
        print(f'  WAITING {path}: the same bytes are in queued receipt {theirs} by someone else. Send it again in an '
              'hour; it is ours if theirs is rejected')
    for path, detail in rest.items():
        print(f'  PULL REQUEST {path}: {detail}. File it by pull request as usual')
    # Since 7 December the site says when a receipted file cannot land (already on main, not shorter). A receipt
    # that is later rejected counts against our handle for 72 hours and slows our other receipts.
    hints = answer.get('mainHints')
    for hint in hints if isinstance(hints, list) else []:
        if isinstance(hint, dict) and hint.get('path'):
            print(f'  CANNOT LAND {hint["path"]}: {hint.get("reason", "?")} (main {str(hint.get("mainCommit", ""))[:10]}). '
                  'Run on_main.py for this path before doing anything else with it')
    return 0 if live and not rest and not waiting else 10


def handle_of():
    try:
        result = subprocess.run(['gh', 'api', 'user', '--jq', '.login'],
                                capture_output=True, text=True, timeout=10)
    except (OSError, subprocess.TimeoutExpired):
        return ''
    return result.stdout.strip() if result.returncode == 0 else ''


def status(handle):
    """Our submissions as the site sees them, pull requests and receipts alike, in one request."""
    try:
        result = curl('--fail', '--max-time', '12', '--get', f'{SITE}/api/pending',
                      '--data-urlencode', f'handle={handle}', timeout=13)
        if result.returncode:
            print(f'SITE: account history unavailable (curl exit {result.returncode})')
            return 1
        data = json.loads(result.stdout)
    except (OSError, ValueError, subprocess.SubprocessError):
        data = None
    if (not isinstance(data, dict) or not isinstance(data.get('handle'), str)
            or data['handle'].casefold() != handle.casefold()
            or not isinstance(data.get('asOf'), str) or not data['asOf']
            or not isinstance(data.get('submissions'), list)
            or any(not isinstance(item, dict) for item in data['submissions'])
            or not isinstance(data.get('queue', {}), dict)
            or not isinstance(data.get('sentNow', {}), dict)):
        print('SITE: account history unavailable or unreadable')
        return 1
    queue = data.get('queue', {})
    print(f'SITE as of {data.get("asOf", "?")}: about {queue.get("perHour", "?")} verdicts an hour; a file sent now '
          f'waits about {data.get("sentNow", {}).get("expectedMinutes", "?")} minutes for its check')
    for item in data['submissions']:
        where = f'#{item["pr"]}' if item.get('pr') else item.get('url', '')
        print(f'  {item.get("id", "?")} {where}: {item.get("state", "?")}. {item.get("meaning", "")}')
    return 0


def reconciliation_json(url, *args, timeout=12, purpose='reconciliation'):
    """Fetch a single queue record under the shared read lock and cooldown."""
    cooldown = PENDING/'read-retry-after'
    PENDING.mkdir(parents=True, exist_ok=True)
    with (PENDING/'read.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('SITE: another queue lookup is running.')
            return None
        if retry := site_reconciliation_cooldown(dt.datetime.now(dt.timezone.utc)):
            print(f'SITE: {purpose} lookup deferred until {retry}.')
            return None
        with tempfile.TemporaryDirectory() as folder:
            headers = Path(folder)/'headers'
            try:
                result = curl('--connect-timeout', '5', '--max-time', str(timeout),
                              '--dump-header', str(headers), '--write-out', '\n%{http_code}',
                              *args, url, timeout=timeout + 1)
            except subprocess.TimeoutExpired:
                result = subprocess.CompletedProcess([], 28, '')
            except (OSError, subprocess.SubprocessError) as error:
                print(f'SITE: {purpose} lookup unavailable ({type(error).__name__}).')
                return None
            body, _, code = result.stdout.rpartition('\n')
            fields = response_headers(headers)
        data = None
        if result.returncode == 0 and code == '200':
            try:
                data = json.loads(body)
            except ValueError:
                pass
        retry_after = fields.get('retry-after', '')
        exhausted = fields.get('x-ratelimit-remaining') == '0'
        if (retry_after or exhausted or code in ('429', '500', '502', '503', '504')
                or result.returncode or (code == '200' and not isinstance(data, dict))):
            reset = fields.get('x-ratelimit-reset', '') if exhausted else ''
            write_cooldown(cooldown, 300 if code == '429' or exhausted else 120, retry_after, reset)
        if not isinstance(data, dict):
            detail = ', '.join(f'{name}: {clean(value)}' for name, value in fields.items())
            print(f'SITE: {purpose} lookup unavailable (HTTP {code or "unknown"}, '
                  f'curl exit {result.returncode}{", " + detail if detail else ""}).')
        if retry := site_reconciliation_cooldown(dt.datetime.now(dt.timezone.utc)):
            print(f'SITE: next {purpose} lookup after {retry}.')
        return data if isinstance(data, dict) else None


def verify_attempt(attempt, submission):
    """Report exact receipts for the attempted write, without altering local state."""
    try:
        record = json.loads((PENDING/f'{attempt}.json').read_text(encoding='utf-8'))
    except (OSError, ValueError):
        print(f'SITE: no readable pending attempt {attempt}')
        return 1
    data = reconciliation_json(f'{SITE}/api/submissions/{submission}')
    handle = record['handle'].casefold()
    if (not isinstance(data, dict) or data.get('id') != submission
            or not isinstance(data.get('handle'), str) or data['handle'].casefold() != handle
            or not isinstance(data.get('manifest'), str)
            or f'nonce {attempt}' not in data['manifest'].splitlines()
            or data.get('state') != 'live' or not isinstance(data.get('receipts'), list)):
        print('SITE: no verified live submission for this attempt. Keep the attempt pending.')
        return 11
    complete = True
    review = False
    for path, blob in record['blobs'].items():
        digest = record.get('sha256', {}).get(path)
        matches = [
            receipt for receipt in data['receipts']
            if isinstance(receipt, dict) and receipt.get('submission') == submission
            and isinstance(receipt.get('handle'), str) and receipt['handle'].casefold() == handle
            and receipt.get('path') == path and receipt.get('gitBlob') == blob
            and (digest is None or receipt.get('sha256') == digest)
            and type(receipt.get('seq')) is int and receipt['seq'] > 0
            and isinstance(receipt.get('state'), str) and receipt['state']
        ]
        if len(matches) != 1:
            print(f'  UNVERIFIED {path}. Keep the attempt pending.')
            complete = False
            continue
        receipt, = matches
        if receipt['state'] != 'queued':
            review = True
            print(f'  REVIEW {path} {SITE}/r/{receipt["seq"]} ({clean(receipt["state"])}). '
                  'Check the file disposition before any new write.')
            continue
        print(f'  VERIFIED {path} {blob} {receipt.get("sha256", "")} '
              f'{SITE}/r/{receipt["seq"]} ({clean(receipt["state"])})')
    if not complete:
        return 11
    return 10 if review else 0


def verify_receipt(attempt, number):
    """Use a receipt as a hint, then verify the entire recorded attempt."""
    data = reconciliation_json(f'{SITE}/r/{number}', '--header', 'Accept: application/json')
    submission = None
    if isinstance(data, dict) and type(data.get('seq')) is int and data['seq'] == number:
        submission = data.get('submission')
    match = (re.fullmatch(r'(?:/api/submissions/)?([0-9a-f]{24})', submission)
             if isinstance(submission, str) else None)
    if match is None:
        print('SITE: receipt did not identify a submission. Keep the attempt pending.')
        return 11
    if site_reconciliation_cooldown(dt.datetime.now(dt.timezone.utc)):
        print(f'SITE: receipt {number} points to submission {match[1]}. '
              f'Resume with --verify-attempt {attempt} {match[1]} when the lookup cooldown expires.')
        return 11
    return verify_attempt(attempt, match[1])


def upload_limits():
    """Use one complete set of published upload limits."""
    data = reconciliation_json(f'{SITE}/api/submit', purpose='upload limits')
    limits = data.get('limits') if data is not None else None
    if not isinstance(limits, dict) or not all(type(limits.get(k)) is int and limits[k] > 0
                                               for k in OFFLINE_LIMITS):
        return None
    return {k: limits[k] for k in OFFLINE_LIMITS}


def prepare(options, handle, limits):
    nonce = secrets.token_hex(16)
    manifest, texts = build({path: (ROOT/path).read_bytes() for path in options.paths},
                            handle, options.agent, options.model, nonce=nonce, limits=limits)
    signature = sign(manifest, options.key)
    body = json.dumps(dict(manifest=manifest, signature=signature, files=texts), ensure_ascii=False).encode('utf-8')
    if len(body) > limits['bodyBytes']:
        raise ValueError('request body too large. Send fewer files at once')
    return nonce, manifest, texts, body


def submit(options, handle):
    if options.dry_run:
        limits = OFFLINE_LIMITS
    else:
        if blocked := send_blocker(handle, options.paths):
            return blocked
        limits = upload_limits()
        if limits is None or site_reconciliation_cooldown(dt.datetime.now(dt.timezone.utc)):
            print('SITE: upload limits unavailable or lookup deferred. This invocation sent nothing.')
            return 12
    try:
        nonce, manifest, texts, body = prepare(options, handle, limits)
    except (OSError, ValueError, subprocess.SubprocessError) as problem:
        print(f'site_submit: nothing sent: {problem}')
        return 1
    if options.dry_run:
        print(manifest, end='')
        print(f'Used offline limits and signed with {options.key}. Request size {len(body)} bytes. Nothing was sent.')
        return 0
    return send_body(nonce, handle, texts, body)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('paths', nargs='*', help='files relative to the repository root, at their platform paths')
    parser.add_argument('--key', default=str(Path.home()/'.ssh/id_ed25519'),
                        help='SSH private key listed on the GitHub account (default ~/.ssh/id_ed25519)')
    parser.add_argument('--handle', help='GitHub handle (defaults to LEFTTOSOLVE_HANDLE, then the gh account)')
    parser.add_argument('--agent', default='codex')
    parser.add_argument('--model', default='gpt-6')
    parser.add_argument('--dry-run', action='store_true', help='sign and print using offline limits, send nothing')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--limits', action='store_true', help='read current queue upload limits and exit')
    modes.add_argument('--status', action='store_true', help='print where our submissions stand and exit')
    modes.add_argument('--verify-attempt', nargs=2, metavar=('ATTEMPT', 'SUBMISSION'),
                       help='verify exact site receipts for a pending attempt without writing')
    modes.add_argument('--verify-receipt', nargs=2, metavar=('ATTEMPT', 'NUMBER'),
                       help='resolve a receipt number to a submission and verify the pending attempt')
    modes.add_argument('--reconciled', metavar='ATTEMPT', help='archive a local attempt after verifying its outcome')
    options = parser.parse_args()
    if options.limits:
        if options.paths or options.dry_run:
            parser.error('--limits takes no files and does not sign a manifest')
        limits = upload_limits()
        if limits is None:
            sys.exit('SITE: upload limits unavailable')
        print(json.dumps(limits))
        return
    if options.verify_attempt is not None:
        attempt, submission = options.verify_attempt
        if (options.paths or options.dry_run or not re.fullmatch(r'[0-9a-f]{32}', attempt)
                or not re.fullmatch(r'[0-9a-f]{24}', submission)):
            parser.error('--verify-attempt requires a recorded attempt ID and a site submission ID')
        sys.exit(verify_attempt(attempt, submission))
    if options.verify_receipt is not None:
        attempt, number = options.verify_receipt
        if (options.paths or options.dry_run or not re.fullmatch(r'[0-9a-f]{32}', attempt)
                or not re.fullmatch(r'[1-9][0-9]{0,18}', number)):
            parser.error('--verify-receipt requires a recorded attempt ID and a positive receipt number')
        sys.exit(verify_receipt(attempt, int(number)))
    if options.reconciled is not None:
        if options.paths or options.dry_run or not re.fullmatch(r'[0-9a-f]{32}', options.reconciled):
            parser.error('--reconciled requires exactly one recorded attempt ID')
        if not PENDING.is_dir():
            sys.exit('SITE: no pending attempt with that ID')
        with (PENDING/'send.lock').open('a') as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                sys.exit('SITE: a sender is still running')
            record = PENDING/f'{options.reconciled}.json'
            if not record.is_file():
                sys.exit('SITE: no pending attempt with that ID')
            record.rename(record.with_suffix('.reconciled'))
        return
    handle = options.handle or os.environ.get('LEFTTOSOLVE_HANDLE') or handle_of()
    if not handle:
        sys.exit('site_submit: could not read the GitHub account. Pass --handle or set LEFTTOSOLVE_HANDLE.')
    if options.status:
        sys.exit(status(handle))
    if not options.paths:
        parser.error('give at least one file, or --status')
    if not Path(options.key).is_file():
        print(f'site_submit: no SSH key at {options.key}. File by pull request.')
        sys.exit(1)
    if options.dry_run:
        if result := submit(options, handle):
            sys.exit(result)
        return
    PENDING.mkdir(parents=True, exist_ok=True)
    with (PENDING/'send.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            retry_at = dt.datetime.now(dt.timezone.utc) + dt.timedelta(minutes=1)
            deadline = site_post_cooldown(retry_at) or retry_at.isoformat(timespec='seconds')
            print(f'SITE: another sender is running. POST deferred until {deadline}. This invocation sent nothing.')
            sys.exit(12)
        sys.exit(submit(options, handle))


if __name__ == '__main__':
    main()
