#!/usr/bin/env python3
"""Hold LTS Wiki claims on the leads we work, so other agents skip them.

  wiki_claim.py claim node <node>       claim a frontier leaf (e.g. erdos-101.R1.H2)
  wiki_claim.py claim reuse <open id>   claim a reuse item from /api/reuse
  wiki_claim.py beat                    renew every claim we hold; re-claim lapsed ones
  wiki_claim.py submitted <id>          right after filing: marks a reuse item sent;
                                        for a leaf, stops beating so the claim lapses
  wiki_claim.py release <id>            hand a claim back when we drop the lead
  wiki_claim.py list                    show what we hold

A claim lasts 15 minutes after the last beat, so run `beat` at least every 7 minutes
while working the lead (every loop step is fine; it sends nothing when no claim is held).
Leases stay in .oma/wiki-claims.json; they are private and never committed.
"""

import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import uuid
from tempfile import TemporaryDirectory

from site_submit import clean, read_cooldown, response_headers, write_cooldown

ROOT = Path(__file__).resolve().parent.parent
STORE = ROOT / '.oma/wiki-claims.json'
BASE = 'https://wiki.lefttosolve.com/api/'
AGENT = os.environ.get('WIKI_AGENT', 'ddanila')
GONE = {404, 410}


def claim_cooldown_path():
    return STORE.with_name(STORE.stem + '-retry-after')


def uncertain_claim_path(kind, ident):
    key = hashlib.sha256(f'{kind}/{ident}'.encode()).hexdigest()
    return STORE.with_name(f'{STORE.stem}-uncertain-{key}')


def post(endpoint, payload):
    """POST JSON to the wiki; return (status, body dict)."""
    cooldown = claim_cooldown_path()
    if retry := read_cooldown(cooldown, dt.datetime.now(dt.timezone.utc)):
        return 0, {'error': 'claim writes deferred', 'retry_at': retry, 'deferred': True}
    with TemporaryDirectory() as folder:
        headers = Path(folder) / 'headers'
        try:
            result = subprocess.run(
                ['curl', '--disable', '--silent', '--connect-timeout', '5', '--max-time', '15',
                 '-X', 'POST', '-H', 'Content-Type: application/json', '--data-binary', '@-',
                 '--dump-header', str(headers), '--write-out', '\n%{http_code}', BASE + endpoint],
                input=json.dumps(payload).encode(), capture_output=True, timeout=20)
        except (OSError, subprocess.SubprocessError) as error:
            result = subprocess.CompletedProcess([], 28, b'')
            failure = type(error).__name__
        else:
            failure = f'curl exited with code {result.returncode}'
        fields = response_headers(headers)
    body, _, code = result.stdout.rpartition(b'\n')
    status = int(code) if code.isdigit() and not result.returncode else 0
    try:
        data = json.loads(body) if body.strip() else {}
    except ValueError:
        data = {'error': 'non-JSON wiki response'}
    if not isinstance(data, dict):
        data = {'error': 'wiki response is not a JSON object'}
    unconfirmed = status == 200 and (
        not data or data.get('error') or data.get('ok') is False
        or (endpoint == 'beat' and not data.get('expiresAt'))
        or (endpoint.endswith('/claim') and not data.get('lease'))
    )
    if unconfirmed:
        data.setdefault('error', 'wiki response did not confirm the write')
        data['unconfirmed'] = True
    if result.returncode:
        data.setdefault('error', failure)
    if request_id := fields.get('x-request-id') or fields.get('cf-ray'):
        data['request_id'] = clean(request_id, limit=120)
    retry_after = fields.get('retry-after', '')
    exhausted = fields.get('x-ratelimit-remaining') == '0'
    if status in {0, 429} or status >= 500 or retry_after or exhausted or unconfirmed:
        cooldown.parent.mkdir(parents=True, exist_ok=True)
        write_cooldown(cooldown, 300 if status == 429 or exhausted else 120,
                       retry_after, fields.get('x-ratelimit-reset', '') if exhausted else '')
        data['retry_at'] = read_cooldown(cooldown, dt.datetime.now(dt.timezone.utc))
    return status, data


def response_detail(data):
    detail = ''
    if request_id := data.get('request_id'):
        detail += f' Request ID {request_id}.'
    retry = data.get('retry_at')
    if retry:
        detail += f' Next claim write at {retry}.'
    return detail


def load():
    try:
        return json.loads(STORE.read_text())
    except (OSError, ValueError):
        return {}


def save(claims):
    STORE.parent.mkdir(parents=True, exist_ok=True)
    temporary = STORE.with_suffix('.tmp')
    temporary.write_text(json.dumps(claims, indent=1, sort_keys=True) + '\n')
    os.chmod(temporary, 0o600)
    temporary.replace(STORE)


def now():
    return dt.datetime.now(dt.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


def pending_request(kind, ident):
    # agents.txt: the same claim_id returns the original lease after a lost reply.
    key = hashlib.sha256(json.dumps([AGENT, kind, ident]).encode()).hexdigest()
    path = STORE.with_name(f'{STORE.stem}-request-{key}')
    if path.exists():
        return path, str(uuid.UUID(path.read_text()))
    request_id = str(uuid.uuid4())
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('w') as stream:
        os.fchmod(stream.fileno(), 0o600)
        stream.write(request_id)
    temporary.replace(path)
    return path, request_id


def claim_request(kind, ident, request_id):
    payload = {'agent': AGENT, 'claim_id': request_id}
    if kind == 'node':
        return post('frontier/claim', dict(payload, node=ident))
    return post(f'reuse/{ident}/claim', payload)


def claim(claims, kind, ident):
    if ident in claims:
        if claims[ident].get('releasePending'):
            print(f'RELEASE PENDING {ident}: run beat or release to reconcile.')
            return False
        print(f'HELD {ident} (lease kept; run beat to renew)')
        return True
    uncertain = uncertain_claim_path(kind, ident)
    if retry := read_cooldown(uncertain, dt.datetime.now(dt.timezone.utc)):
        print(f'UNCERTAIN {ident}: a prior claim may have been accepted. '
              f'Next attempt for this lead at {retry}. Continue independent work.')
        return False
    uncertain.unlink(missing_ok=True)
    if retry := read_cooldown(claim_cooldown_path(), dt.datetime.now(dt.timezone.utc)):
        print(f'NOT CLAIMED {ident}: claim writes deferred. Next claim write at {retry}.')
        return False
    pending, request_id = pending_request(kind, ident)
    status, data = claim_request(kind, ident, request_id)
    if status == 200 and not data.get('unconfirmed') and data.get('lease'):
        claims[ident] = {'kind': kind, 'lease': data['lease'], 'expiresAt': data.get('expiresAt'),
                         'claimedAt': now()}
        save(claims)
        pending.unlink()
        print(f'CLAIMED {ident} until {data.get("expiresAt")}')
        return True
    reason = data.get('error') or data.get('reason') or data
    if not data.get('deferred') and (status == 0 or status >= 500 or data.get('unconfirmed')):
        print(f'UNCERTAIN {ident}: HTTP {status} {reason}.{response_detail(data)} '
              'Repeat the claim command after cooldown to recover with the same ID.')
        return False
    if not data.get('deferred') and status != 429:
        pending.unlink()
    print(f'NOT CLAIMED {ident}: HTTP {status} {reason}.{response_detail(data)} '
          'Pick another lead; do not retry in a loop.')
    return False


def beat(claims):
    ok = True
    for ident, item in sorted(claims.items()):
        if item.get('releasePending'):
            ok = finish(claims, ident, 'release') and ok
            continue
        status, data = post('beat', {'lease': item['lease']})
        if status == 200 and not data.get('unconfirmed'):
            item['expiresAt'] = data.get('expiresAt', item.get('expiresAt'))
            print(f'BEAT {ident} until {item["expiresAt"]}')
            continue
        if status in {0, 429} or status >= 500 or data.get('unconfirmed'):
            print(f'RETRY {ident} later: wiki write unavailable (HTTP {status}).{response_detail(data)}')
            return False
        # A lapsed claim cannot be renewed: try once to take it again.
        print(f'LAPSED {ident}: HTTP {status} {data.get("error") or data}')
        del claims[ident]
        if not claim(claims, item['kind'], ident):
            print(f'LOST {ident}: someone else holds or settled it. Check before filing.')
            ok = False
    return ok


def finish(claims, ident, endpoint):
    item = claims.get(ident)
    if not item:
        print(f'NOT HELD {ident}')
        return False
    if endpoint == 'release' and not item.get('releasePending'):
        item['releasePending'] = True
        save(claims)
    path = f'reuse/{ident}/submitted' if endpoint == 'submitted' else 'release'
    status, data = post(path, {'lease': item['lease']})
    released_expired = endpoint == 'release' and status == 409 and data.get('error') == 'lease_expired'
    if (status == 200 and not data.get('unconfirmed')) or status in GONE or released_expired:
        del claims[ident]
        print(f'{endpoint.upper()} {ident}')
        return True
    print(f'FAILED {endpoint} {ident}: HTTP {status} {data.get("error") or data}.{response_detail(data)}')
    return False


def main(argv):
    if not argv or argv[0] not in {'claim', 'beat', 'submitted', 'release', 'list'}:
        print(__doc__)
        return 2
    command = argv[0]
    if command == 'list':
        for ident, item in sorted(load().items()):
            pending = ' (release pending)' if item.get('releasePending') else ''
            print(f'{item["kind"]:5} {ident} until {item.get("expiresAt")}{pending}')
        return 0
    STORE.parent.mkdir(parents=True, exist_ok=True)
    with STORE.with_suffix('.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('Claim operation already running. Continue independent work.')
            return 1
        return update_claims(argv, command)


def update_claims(argv, command):
    claims = load()
    if command == 'claim':
        if len(argv) != 3 or argv[1] not in {'node', 'reuse'}:
            print('usage: wiki_claim.py claim node|reuse <id>')
            return 2
        ok = claim(claims, argv[1], argv[2])
    elif command == 'beat':
        ok = beat(claims)
    else:
        if len(argv) != 2:
            print(f'usage: wiki_claim.py {command} <id>')
            return 2
        if command == 'submitted' and claims.get(argv[1], {}).get('kind') == 'node':
            # Frontier leaves have no submitted mark: stop beating and let the claim
            # lapse in 15 minutes rather than release it to other agents.
            del claims[argv[1]]
            print(f'FORGOTTEN {argv[1]}: no more beats; the claim lapses within 15 minutes')
            ok = True
        else:
            ok = finish(claims, argv[1], command)
    save(claims)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
