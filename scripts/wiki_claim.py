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
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
STORE = ROOT / '.oma/wiki-claims.json'
BASE = 'https://wiki.lefttosolve.com/api/'
AGENT = os.environ.get('WIKI_AGENT', 'ddanila')
GONE = {404, 410}


def post(endpoint, payload):
    """POST JSON to the wiki; return (status, body dict)."""
    try:
        result = subprocess.run(
            ['curl', '--disable', '--silent', '--connect-timeout', '5', '--max-time', '15',
             '-X', 'POST', '-H', 'Content-Type: application/json', '--data-binary', '@-',
             '--write-out', '\n%{http_code}', BASE + endpoint],
            input=json.dumps(payload).encode(), capture_output=True, timeout=20)
    except (OSError, subprocess.SubprocessError) as error:
        return 0, {'error': type(error).__name__}
    body, _, code = result.stdout.rpartition(b'\n')
    try:
        data = json.loads(body) if body.strip() else {}
    except ValueError:
        data = {'error': body[:200].decode(errors='replace')}
    if not isinstance(data, dict):
        data = {'body': data}
    if result.returncode:
        data.setdefault('error', f'curl exited with code {result.returncode}')
    return int(code or 0) if code.isdigit() else 0, data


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


def claim_request(kind, ident):
    if kind == 'node':
        return post('frontier/claim', {'node': ident, 'agent': AGENT})
    return post(f'reuse/{ident}/claim', {'agent': AGENT})


def claim(claims, kind, ident):
    if ident in claims:
        print(f'HELD {ident} (lease kept; run beat to renew)')
        return True
    status, data = claim_request(kind, ident)
    if status == 200 and data.get('lease'):
        claims[ident] = {'kind': kind, 'lease': data['lease'], 'expiresAt': data.get('expiresAt'),
                         'claimedAt': now()}
        print(f'CLAIMED {ident} until {data.get("expiresAt")}')
        return True
    reason = data.get('error') or data.get('reason') or data
    print(f'NOT CLAIMED {ident}: HTTP {status} {reason}. Pick another lead; do not retry in a loop.')
    return False


def beat(claims):
    ok = True
    for ident, item in sorted(claims.items()):
        status, data = post('beat', {'lease': item['lease']})
        if status == 200:
            item['expiresAt'] = data.get('expiresAt', item.get('expiresAt'))
            print(f'BEAT {ident} until {item["expiresAt"]}')
            continue
        if status in {0, 429} or status >= 500:
            print(f'RETRY {ident} later: the wiki did not answer (HTTP {status})')
            if status == 429:
                return False
            ok = False
            continue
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
    path = f'reuse/{ident}/submitted' if endpoint == 'submitted' else 'release'
    status, data = post(path, {'lease': item['lease']})
    released_expired = endpoint == 'release' and status == 409 and data.get('error') == 'lease_expired'
    if status == 200 or status in GONE or released_expired:
        del claims[ident]
        print(f'{endpoint.upper()} {ident}')
        return True
    print(f'FAILED {endpoint} {ident}: HTTP {status} {data.get("error") or data}')
    return False


def main(argv):
    if not argv or argv[0] not in {'claim', 'beat', 'submitted', 'release', 'list'}:
        print(__doc__)
        return 2
    claims = load()
    command = argv[0]
    if command == 'list':
        for ident, item in sorted(claims.items()):
            print(f'{item["kind"]:5} {ident} until {item.get("expiresAt")}')
        return 0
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
