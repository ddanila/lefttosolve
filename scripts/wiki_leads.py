#!/usr/bin/env python3
"""Read one wiki lead list with a bounded request and a local screening cache."""

import argparse
import datetime as dt
import fcntl
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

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


def read_leads(directory, kind, *, local_only=False):
    cache = directory / f'{kind}.json'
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
                    payload, diagnostic = fetch(ENDPOINTS[kind])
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


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('list', choices=ENDPOINTS)
    parser.add_argument('--local-only', action='store_true', help='read the saved list without a network request')
    args = parser.parse_args()
    report = read_leads(CACHE_DIRECTORY, args.list, local_only=args.local_only)
    print(json.dumps(report))
    sys.exit(2 if report['source'] == 'unavailable' else 0)
