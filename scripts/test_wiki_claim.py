#!/usr/bin/env python3
import contextlib
import fcntl
import io
import json
import uuid
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
import unittest
from unittest import mock

import wiki_claim


class WikiClaimTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        patcher = mock.patch.object(wiki_claim, 'STORE', Path(directory.name) / 'claims.json')
        patcher.start()
        self.addCleanup(patcher.stop)
        self.calls = []
        self.answers = []

    def fake_post(self, endpoint, payload):
        self.calls.append((endpoint, payload))
        return self.answers.pop(0)

    def run_cli(self, *argv):
        output = io.StringIO()
        with mock.patch.object(wiki_claim, 'post', self.fake_post), contextlib.redirect_stdout(output):
            code = wiki_claim.main(list(argv))
        return code, output.getvalue()

    def test_claim_stores_the_lease(self):
        self.answers = [(200, {'ok': True, 'lease': 'L1', 'expiresAt': 'T'})]
        code, out = self.run_cli('claim', 'reuse', '42')
        self.assertEqual(code, 0)
        request_id = self.calls[0][1]['claim_id']
        self.assertEqual(uuid.UUID(request_id).version, 4)
        self.assertEqual(self.calls, [('reuse/42/claim', {'agent': wiki_claim.AGENT,
                                                         'claim_id': request_id})])
        self.assertEqual(wiki_claim.load()['42']['lease'], 'L1')
        self.assertIn('CLAIMED 42', out)

    def test_a_held_item_is_not_claimed(self):
        self.answers = [(409, {'error': 'claim_already_active'})]
        code, out = self.run_cli('claim', 'node', 'erdos-1.R1')
        self.assertEqual(code, 1)
        self.assertEqual(wiki_claim.load(), {})
        self.assertIn('claim_already_active', out)

    def test_beat_renews_and_reclaims_a_lapsed_claim(self):
        wiki_claim.save({'a': {'kind': 'node', 'lease': 'La'}, 'b': {'kind': 'reuse', 'lease': 'Lb'}})
        self.answers = [(200, {'expiresAt': 'T2'}), (404, {'error': 'unknown_lease'}),
                        (200, {'lease': 'Lb2', 'expiresAt': 'T3'})]
        code, out = self.run_cli('beat')
        self.assertEqual(code, 0)
        claims = wiki_claim.load()
        self.assertEqual(claims['a']['expiresAt'], 'T2')
        self.assertEqual(claims['b']['lease'], 'Lb2')
        self.assertEqual(self.calls[2][0], 'reuse/b/claim')

    def test_beat_keeps_the_lease_when_the_wiki_is_down(self):
        wiki_claim.save({'a': {'kind': 'node', 'lease': 'La'}})
        self.answers = [(502, {})]
        code, out = self.run_cli('beat')
        self.assertEqual(code, 1)
        self.assertEqual(wiki_claim.load()['a']['lease'], 'La')
        self.assertEqual(len(self.calls), 1)

    def test_beat_reports_a_lost_claim(self):
        wiki_claim.save({'a': {'kind': 'node', 'lease': 'La'}})
        self.answers = [(410, {}), (409, {'error': 'claim_already_active'})]
        code, out = self.run_cli('beat')
        self.assertEqual(code, 1)
        self.assertIn('LOST a', out)
        self.assertEqual(wiki_claim.load(), {})

    def test_beat_keeps_a_rate_limited_lease_without_retrying(self):
        wiki_claim.save({'a': {'kind': 'node', 'lease': 'La'}, 'b': {'kind': 'node', 'lease': 'Lb'}})
        self.answers = [(429, {})]
        code, out = self.run_cli('beat')
        self.assertEqual(code, 1)
        self.assertIn('RETRY a later', out)
        self.assertEqual(wiki_claim.load()['a']['lease'], 'La')
        self.assertEqual(wiki_claim.load()['b']['lease'], 'Lb')
        self.assertEqual(self.calls, [('beat', {'lease': 'La'})])

    def test_submitted_marks_a_reuse_item(self):
        wiki_claim.save({'42': {'kind': 'reuse', 'lease': 'L1'}})
        self.answers = [(200, {'ok': True})]
        code, _ = self.run_cli('submitted', '42')
        self.assertEqual(code, 0)
        self.assertEqual(self.calls, [('reuse/42/submitted', {'lease': 'L1'})])
        self.assertEqual(wiki_claim.load(), {})

    def test_submitted_leaf_is_forgotten_without_release(self):
        wiki_claim.save({'x.R1': {'kind': 'node', 'lease': 'L1'}})
        code, out = self.run_cli('submitted', 'x.R1')
        self.assertEqual(code, 0)
        self.assertEqual(self.calls, [])
        self.assertEqual(wiki_claim.load(), {})

    def test_release(self):
        wiki_claim.save({'x.R1': {'kind': 'node', 'lease': 'L1'}})
        self.answers = [(200, {'ok': True})]
        code, _ = self.run_cli('release', 'x.R1')
        self.assertEqual(code, 0)
        self.assertEqual(self.calls, [('release', {'lease': 'L1'})])

    def test_beat_retries_uncertain_release_without_renewing(self):
        wiki_claim.save({'x.R1': {'kind': 'node', 'lease': 'L1'}})
        self.answers = [(0, {'error': 'transport timeout'}), (200, {'ok': True})]
        self.assertEqual(self.run_cli('release', 'x.R1')[0], 1)
        self.assertTrue(wiki_claim.load()['x.R1']['releasePending'])
        self.assertEqual(self.run_cli('claim', 'node', 'x.R1')[0], 1)
        self.assertEqual(self.run_cli('beat')[0], 0)
        self.assertEqual(self.calls, [('release', {'lease': 'L1'}),
                                      ('release', {'lease': 'L1'})])
        self.assertEqual(wiki_claim.load(), {})

    def test_expired_release_is_forgotten_and_never_renewed(self):
        wiki_claim.save({'x.R1': {'kind': 'node', 'lease': 'L1'}})
        self.answers = [(409, {'error': 'lease_expired'})]
        code, _ = self.run_cli('release', 'x.R1')
        self.assertEqual(code, 0)
        code, _ = self.run_cli('beat')
        self.assertEqual(code, 0)
        self.assertEqual(wiki_claim.load(), {})
        self.assertEqual(self.calls, [('release', {'lease': 'L1'})])

    def test_gateway_failure_persists_retry_after_without_reposting(self):
        def gateway(args, **kwargs):
            Path(args[args.index('--dump-header') + 1]).write_text(
                'HTTP/2 502\nRetry-After: 600\nCF-Ray: sample-TLL\n')
            return CompletedProcess(args, 0, b'<!DOCTYPE html><title>502</title>\n502')

        with mock.patch.object(wiki_claim.subprocess, 'run', side_effect=gateway) as run:
            status, failed = wiki_claim.post('beat', {'lease': 'L1'})
            self.assertEqual(status, 502)
            self.assertEqual(failed['error'], 'non-JSON wiki response')
            self.assertIn('Request ID sample-TLL.', wiki_claim.response_detail(failed))
            status, deferred = wiki_claim.post('release', {'lease': 'L1'})
            self.assertEqual(status, 0)
            self.assertEqual(deferred['retry_at'], failed['retry_at'])
            run.assert_called_once()

    def test_unconfirmed_success_preserves_lease_and_defers_writes(self):
        claims = {'a': {'kind': 'node', 'lease': 'La', 'expiresAt': 'T'}}
        replies = [
            (['release', 'a'], b'<!DOCTYPE html>'),
            (['release', 'a'], b'[]'),
            (['beat'], b'{"ok": true}'),
        ]
        for argv, body in replies:
            with self.subTest(argv=argv, body=body):
                wiki_claim.save(claims)
                cooldown = wiki_claim.STORE.with_name(wiki_claim.STORE.stem + '-retry-after')
                cooldown.unlink(missing_ok=True)
                reply = CompletedProcess([], 0, body + b'\n200')
                output = io.StringIO()
                with mock.patch.object(wiki_claim.subprocess, 'run', return_value=reply) as run:
                    with contextlib.redirect_stdout(output):
                        self.assertEqual(wiki_claim.main(argv), 1)
                        self.assertEqual(wiki_claim.main(argv), 1)
                    run.assert_called_once()
                expected = {'a': dict(claims['a'])}
                if argv[0] == 'release':
                    expected['a']['releasePending'] = True
                self.assertEqual(wiki_claim.load(), expected)
                self.assertIn('HTTP 200', output.getvalue())
                self.assertIn('Next claim write at', output.getvalue())

    def test_transport_timeout_keeps_a_separate_claim_store(self):
        claims = {'a': {'kind': 'node', 'lease': 'La'}}
        wiki_claim.save(claims)
        with mock.patch.object(wiki_claim.subprocess, 'run',
                               return_value=CompletedProcess([], 28, b'\n000')) as run:
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(wiki_claim.main(['beat']), 1)
                self.assertEqual(wiki_claim.main(['beat']), 1)
            run.assert_called_once()
        self.assertEqual(wiki_claim.load(), claims)

    def test_lost_reply_reuses_private_request_id_after_cooldown(self):
        for kind in ('node', 'reuse'):
            with self.subTest(kind=kind):
                argv = ['claim', kind, kind]
                answers = [CompletedProcess([], 28, b'\n000'),
                           CompletedProcess([], 0, b'{"lease":"L"}\n200')]
                with mock.patch.object(wiki_claim.subprocess, 'run', side_effect=answers) as run:
                    with contextlib.redirect_stdout(io.StringIO()) as output:
                        self.assertEqual(wiki_claim.main(argv), 1)
                        self.assertEqual(wiki_claim.main(argv), 1)
                        run.assert_called_once()
                        self.assertNotIn(kind, wiki_claim.load())
                        pending, token = wiki_claim.pending_request(kind, kind)
                        self.assertEqual(pending.stat().st_mode & 0o777, 0o600)
                        wiki_claim.claim_cooldown_path().unlink()
                        self.assertEqual(wiki_claim.main(argv), 0)
                    self.assertNotIn(token, output.getvalue())
                    self.assertEqual(run.call_count, 2)
                    payloads = [json.loads(c.kwargs['input']) for c in run.call_args_list]
                    self.assertEqual(payloads[0]['claim_id'], token)
                    self.assertEqual(payloads[0], payloads[1])
                    self.assertFalse(pending.exists())
                    self.assertEqual(wiki_claim.load()[kind]['lease'], 'L')

    def test_conflict_finishes_request(self):
        self.answers = [(502, {}), (409, {'error': 'claim_already_active'}), (200, {'lease':'L'})]
        for status in (1, 1, 0):
            self.assertEqual(self.run_cli('claim', 'node', 'a')[0], status)
        self.assertEqual(self.calls[0], self.calls[1])
        self.assertNotEqual(self.calls[1], self.calls[2])

    def test_legacy_timeout_without_request_id_still_waits_for_expiry(self):
        self.answers = [(200, {'lease': 'later'})]
        deadline = wiki_claim.uncertain_claim_path('node', 'example.R1')
        wiki_claim.write_cooldown(deadline, 900)
        self.assertEqual(self.run_cli('claim', 'node', 'example.R1')[0], 1)
        self.assertFalse(self.calls)
        deadline.write_text('2000-01-01T00:00:00+00:00')
        self.assertEqual(self.run_cli('claim', 'node', 'example.R1')[0], 0)
        self.assertEqual(wiki_claim.load()['example.R1']['lease'], 'later')
        self.assertFalse(deadline.exists())

    def test_shared_cooldown_does_not_create_uncertain_claim(self):
        self.answers = [(0, {'deferred': True, 'retry_at': 'T'})]
        code, out = self.run_cli('claim', 'node', 'example.R1')
        self.assertEqual(code, 1)
        self.assertIn('NOT CLAIMED', out)
        self.assertFalse(wiki_claim.uncertain_claim_path('node', 'example.R1').exists())

    def test_second_writer_does_not_send_a_claim(self):
        with wiki_claim.STORE.with_suffix('.lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            code, out = self.run_cli('claim', 'node', 'example.R1')
        self.assertEqual(code, 1)
        self.assertIn('already running', out)
        self.assertEqual(self.calls, [])


if __name__ == '__main__':
    unittest.main()
