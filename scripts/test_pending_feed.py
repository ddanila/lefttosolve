"""Offline pending PR diagnostics, independent of site submission cooldowns."""
import datetime as dt
import io
import json
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import discovery


class PendingFeed(unittest.TestCase):
    def lookup(self, code, age=0, extra=''):
        now = dt.datetime.now(dt.timezone.utc)
        path = 'proofs/mo-101.lean'
        body = json.dumps({'asOf': (now - dt.timedelta(seconds=age)).isoformat(), 'earliest': {}})

        def curl(*args, **kwargs):
            header = Path(args[args.index('--dump-header') + 1])
            header.write_text(f'HTTP/1.1 200 Connection established\n\nHTTP/2 {code}\n'
                              f'Set-Cookie: private\nX-Request-Id: abc\n{extra}\n')
            return CompletedProcess(args, 22 if code >= 400 else 0, stdout=body)

        with TemporaryDirectory() as tmp, patch.object(discovery.site_submit, 'curl', side_effect=curl) as call:
            output = io.StringIO()
            with redirect_stdout(output):
                result = discovery.pending([path], Path(tmp), now)
                if result is None:
                    self.assertIsNone(discovery.pending([path], Path(tmp), now))
            call.assert_called_once()
            log = output.getvalue()
            self.assertNotIn('private', log)
            if result is None:
                self.assertIn('retry after', log)
                self.assertIn('deferred until', log)
                self.assertIn('abc', log)
            return result, log

    def test_gateway_failure(self):
        result, log = self.lookup(502)
        self.assertIsNone(result)
        self.assertIn('HTTP 502', log)
        self.assertNotIn('429', log.split('curl exit')[0])

    def test_rate_limit(self):
        result, log = self.lookup(429, extra='Retry-After: 600\nX-RateLimit-Remaining: 0\n')
        self.assertIsNone(result)
        self.assertIn('HTTP 429', log)
        self.assertIn('600', log)

    def test_age_boundary(self):
        self.assertEqual(self.lookup(200, 1800)[0], {'proofs/mo-101.lean': None})
        result, log = self.lookup(200, 1801)
        self.assertIsNone(result)
        self.assertIn('age 1801s', log)
