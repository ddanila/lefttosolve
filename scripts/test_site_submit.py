"""No-network tests of the site queue submitter."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import site_submit

AT = dt.datetime(2026, 12, 4, 12, 0, 5, tzinfo=dt.timezone.utc)
PROOF = b'theorem x : True := trivial\n'


class Manifest(unittest.TestCase):
    def build(self, files):
        return site_submit.build(files, 'owner', 'codex', 'gpt-6', at=AT, nonce='ab'*16)

    def test_the_manifest_has_the_lines_the_platform_client_writes(self):
        manifest, texts = self.build({'proofs/mo-1.lean': PROOF})
        blob = subprocess.run(['git', 'hash-object', '--stdin'], input=PROOF, capture_output=True).stdout.decode().strip()
        self.assertEqual(manifest.splitlines(), [
            'lefttosolve submission v1', 'handle owner', 'agent codex', 'model gpt-6', 'time 2026-12-04T12:00:05Z',
            'nonce '+'ab'*16, site_submit.CONSENT,
            f'file proofs/mo-1.lean {blob} {hashlib.sha256(PROOF).hexdigest()}'])
        self.assertTrue(manifest.endswith('\n'))
        self.assertEqual(texts, {'proofs/mo-1.lean': PROOF.decode()})

    def test_files_are_listed_in_path_order(self):
        manifest, _ = self.build({'reductions/a.R1.lean': b'r', 'proofs/a.R1.H1.lean': b'p'})
        self.assertEqual([line.split()[1] for line in manifest.splitlines() if line.startswith('file ')],
                         ['proofs/a.R1.H1.lean', 'reductions/a.R1.lean'])

    def test_a_file_the_site_cannot_take_is_refused_before_sending(self):
        for files in ({'problems/a1/Proof.lean': b'x'}, {'proofs/../x.lean': b'x'}, {'proofs/a.lean': b'\xff\xfe'},
                      {'proofs/λ.lean': b'x'}, {'proofs/'+'a'*201+'.lean': b'x'}):
            with self.assertRaises(ValueError):
                self.build(files)

    def test_queue_upload_limit_counts_utf8_bytes_and_allows_checker_exceptions(self):
        path = "proofs/a'.R1.H1.lean"
        data = 'ℕ'.encode()*633333 + b'\n'
        self.assertEqual(len(data), 1_900_000)
        _, texts = self.build({path: data})
        self.assertEqual(texts[path].encode(), data)
        with self.assertRaisesRegex(ValueError, 'per file'):
            self.build({path: data+b'x'})

    def test_new_normal_proof_limit_and_eight_megabyte_batch(self):
        files = {f'proofs/a{i}.lean': b'x'*(1850*1024) for i in range(4)}
        files['reductions/a.R1.lean'] = b'r'*(8_000_000-sum(map(len, files.values())))
        _, texts = self.build(files)
        self.assertEqual(sum(map(len, texts.values())), 8_000_000)
        with self.assertRaisesRegex(ValueError, 'file total'):
            self.build({**files, 'statements/b.lean': b'x'})

    def test_file_count_and_manifest_caps_are_independent(self):
        files = {f'proofs/a{i}.lean': PROOF for i in range(200)}
        self.assertEqual(len(self.build(files)[1]), 200)
        with self.assertRaisesRegex(ValueError, '1 to 200'):
            self.build({})
        with self.assertRaisesRegex(ValueError, '1 to 200'):
            self.build({**files, 'proofs/b.lean': PROOF})
        long_paths = {f'statements/{i:0200}.lean': PROOF for i in range(200)}
        with self.assertRaisesRegex(ValueError, 'manifest exceeds'):
            self.build(long_paths)

    def test_agent_and_model_are_reduced_to_plain_text(self):
        manifest, _ = site_submit.build({'proofs/a.lean': PROOF}, 'owner', 'cod\nex', '', at=AT, nonce='00')
        self.assertIn('agent codex', manifest)
        self.assertIn('model unknown', manifest)

    @unittest.skipUnless(shutil.which('ssh-keygen'), 'ssh-keygen is needed')
    def test_the_signature_verifies_in_the_namespace_the_site_checks(self):
        manifest, _ = self.build({'proofs/mo-1.lean': PROOF})
        with tempfile.TemporaryDirectory() as folder:
            key = Path(folder)/'key'
            subprocess.run(['ssh-keygen', '-q', '-t', 'ed25519', '-N', '', '-f', str(key)], check=True)
            signature = Path(folder)/'sig'
            signature.write_text(site_submit.sign(manifest, key))
            check = subprocess.run(['ssh-keygen', '-Y', 'check-novalidate', '-n', 'lefttosolve-submit', '-s', str(signature)],
                                   input=manifest.encode(), capture_output=True)
            self.assertEqual(check.returncode, 0, check.stderr)
            wrong = subprocess.run(['ssh-keygen', '-Y', 'check-novalidate', '-n', 'other', '-s', str(signature)],
                                   input=manifest.encode(), capture_output=True)
            self.assertNotEqual(wrong.returncode, 0)


class Post(unittest.TestCase):
    def test_curl_disables_startup_config_before_other_options(self):
        with patch('site_submit.subprocess.run') as run:
            site_submit.curl('--max-time', '30')
        self.assertEqual(run.call_args.args[0][:2], ['curl', '--disable'])

    def test_gateway_timeout_and_unreadable_response_need_reconciliation(self):
        for result in (
            subprocess.CompletedProcess([], 0, 'Bad Gateway\n502'),
            subprocess.CompletedProcess([], 28, '\n000'),
            subprocess.CompletedProcess([], 7, '\n000'),
            subprocess.CompletedProcess([], 0, 'not json\n200'),
            subprocess.CompletedProcess([], 0, '{"ok": true}\n200'),
            subprocess.TimeoutExpired('curl', 130),
        ):
            with self.subTest(result=result), patch('site_submit.curl') as curl, \
                    patch('site_submit.pause_site_posts') as pause:
                if isinstance(result, Exception):
                    curl.side_effect = result
                else:
                    curl.return_value = result
                answer, detail = site_submit.post(Path('body.json'))
                self.assertIsNone(answer)
                self.assertTrue(detail)
                curl.assert_called_once()
                pause.assert_called_once()

    def test_post_timeout_preserves_received_retry_headers(self):
        def timeout(*args, **kwargs):
            Path(args[args.index('--dump-header') + 1]).write_text(
                'HTTP/2 502\nRetry-After: 600\nX-Request-ID: partial-response\n\n')
            raise subprocess.TimeoutExpired('curl', 32)

        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)), \
                patch('site_submit.curl', side_effect=timeout) as curl:
            answer, detail = site_submit.post(Path(folder)/'body.json')
            self.assertIsNone(answer)
            self.assertIn('x-request-id: partial-response', detail)
            self.assertIn('curl exit 28', detail)
            self.assertIsNotNone(site_submit.site_post_cooldown(
                dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=590)))
            curl.assert_called_once()

    def test_site_gateway_cooldown_defers_new_paths_and_preserves_uncertain_attempt(self):
        path = 'proofs/mo-1.lean'

        def gateway(*args, **kwargs):
            headers = Path(args[args.index('--dump-header') + 1])
            headers.write_text('HTTP/1.1 200 Connection established\nX-Request-ID: proxy\n\n'
                               'HTTP/2 502 Bad Gateway\nRetry-After: 600\n'
                               'X-Request-ID: site-123\nX-RateLimit-Remaining: 4998\n'
                               'Set-Cookie: private\n\n')
            return subprocess.CompletedProcess([], 0, 'Bad Gateway\n502')

        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)), \
                patch('site_submit.LOG', Path(folder)/'receipts.tsv'), \
                patch('site_submit.curl', side_effect=gateway) as curl, patch('builtins.print'):
            nonce = 'ab' * 16
            self.assertEqual(site_submit.send_body(nonce, 'owner', {path: PROOF.decode()}, b'body'), 11)
            now = dt.datetime.now(dt.timezone.utc)
            self.assertIsNotNone(site_submit.site_post_cooldown(now + dt.timedelta(seconds=590)))
            self.assertIsNone(site_submit.site_post_cooldown(now + dt.timedelta(seconds=610)))
            other = {'proofs/mo-2.lean': PROOF.decode()}
            self.assertEqual(site_submit.send_body('cd' * 16, 'owner', other, b'body'), 12)
            self.assertEqual(site_submit.send_body('ef' * 16, 'owner', {path: PROOF.decode()}, b'body'), 11)
            self.assertEqual([attempt for attempt, _ in site_submit.pending_attempts()], [nonce])
            log = site_submit.LOG.read_text()
            self.assertIn('x-request-id: site-123', log)
            self.assertIn('x-ratelimit-remaining: 4998', log)
            self.assertNotIn('proxy', log)
            self.assertNotIn('private', log)
            curl.assert_called_once()

    def test_retry_after_on_other_failure_defers_posts(self):
        for code, body in [('403', 'Forbidden'), ('200', 'not json')]:
            def unusable(*args, **kwargs):
                headers = Path(args[args.index('--dump-header') + 1])
                headers.write_text(f'HTTP/2 {code}\nRetry-After: 600\nX-Request-ID: site-123\n\n')
                return subprocess.CompletedProcess([], 0, f'{body}\n{code}')

            with self.subTest(code=code), tempfile.TemporaryDirectory() as folder, \
                    patch('site_submit.PENDING', Path(folder)), patch('site_submit.curl', side_effect=unusable):
                answer, detail = site_submit.post(Path(folder)/'body.json')
                self.assertIsNone(answer)
                self.assertIn('x-request-id: site-123', detail)
                at = dt.datetime.now(dt.timezone.utc) + dt.timedelta(seconds=590)
                self.assertIsNotNone(site_submit.site_post_cooldown(at))

    def test_site_quota_reset_is_used_only_when_quota_is_exhausted(self):
        for remaining, expected in [('0', True), ('1', False)]:
            def response(*args, **kwargs):
                headers = Path(args[args.index('--dump-header') + 1])
                headers.write_text(f'HTTP/2 200\nX-RateLimit-Remaining: {remaining}\n'
                                   'X-RateLimit-Reset: 4070908800\n\n')
                return subprocess.CompletedProcess([], 0, '{"ok": true, "mode": "live"}\n200')

            with self.subTest(remaining=remaining), tempfile.TemporaryDirectory() as folder, \
                    patch('site_submit.PENDING', Path(folder)), patch('site_submit.curl', side_effect=response):
                answer, _ = site_submit.post(Path(folder)/'body.json')
                self.assertTrue(answer['ok'])
                at = dt.datetime(2098, 12, 31, 23, 59, tzinfo=dt.timezone.utc)
                self.assertEqual(site_submit.site_post_cooldown(at) is not None, expected)

    def test_busy_sender_defers_without_recording_an_attempt(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proof = root/'proofs/mo-1.lean'
            proof.parent.mkdir()
            proof.write_bytes(PROOF)
            key = root/'key'
            key.touch()
            with patch('site_submit.ROOT', root), patch('site_submit.PENDING', root/'pending'), \
                    patch('sys.argv', ['site_submit.py', '--handle', 'owner', '--key', str(key),
                                       'proofs/mo-1.lean']), patch('site_submit.sign', return_value='signature'), \
                    patch('site_submit.fcntl.flock', side_effect=BlockingIOError), \
                    patch('site_submit.post') as post, patch('builtins.print') as output:
                with self.assertRaises(SystemExit) as exit:
                    site_submit.main()
                self.assertEqual(exit.exception.code, 12)
                self.assertIn('This invocation sent nothing', output.call_args.args[0])
                self.assertEqual(site_submit.pending_attempts(), [])
                post.assert_not_called()

    def test_site_cooldown_accepts_http_dates(self):
        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)):
            site_submit.pause_site_posts(120, 'Thu, 01 Jan 2099 00:00:00 GMT')
            self.assertEqual(site_submit.site_post_cooldown(dt.datetime.now(dt.timezone.utc)),
                             '2099-01-01T00:00:00+00:00')

    def test_uncertain_write_records_the_exact_checked_blob(self):
        path = 'proofs/mo-1.lean'
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder)/'receipts.tsv'
            with patch('site_submit.LOG', log), patch('builtins.print'):
                site_submit.log_uncertain('owner', {path: PROOF.decode()}, 'HTTP 502')
            self.assertEqual(log.read_text().strip().split('\t')[1:],
                             ['', path, 'uncertain', f'owner {site_submit.blob_sha(PROOF)} HTTP 502'])


    def test_interrupted_send_is_discoverable_and_duplicate_is_deferred(self):
        path = 'proofs/mo-1.lean'
        texts = {path: PROOF.decode()}
        nonce = 'ab' * 16
        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)):
            with patch('site_submit.post', side_effect=KeyboardInterrupt):
                with self.assertRaises(KeyboardInterrupt):
                    site_submit.send_body(nonce, 'owner', texts, b'body')
            [(attempt, record)] = site_submit.pending_attempts()
            self.assertEqual(attempt, nonce)
            self.assertEqual(record['blobs'], {path: site_submit.blob_sha(PROOF)})
            with patch('site_submit.post') as post, patch('builtins.print'):
                self.assertEqual(site_submit.send_body('cd' * 16, 'OWNER', texts, b'body'), 11)
                post.assert_not_called()

    def test_incomplete_or_conflicting_reply_keeps_attempt_pending(self):
        path = 'proofs/mo-1.lean'
        missing = 'proofs/mo-2.lean'
        texts = {path: PROOF.decode(), missing: PROOF.decode()}
        receipt = dict(path=path, seq=42)
        for rejected in ([], [dict(path=path, reason='not_utf8')], [dict(path=missing)]):
            response = dict(ok=True, mode='live', receipts=[receipt], rejected=rejected)
            with self.subTest(rejected=rejected), tempfile.TemporaryDirectory() as folder:
                with patch('site_submit.PENDING', Path(folder)), patch('site_submit.LOG', Path(folder)/'receipts.tsv'), \
                        patch('site_submit.post', return_value=(response, 'HTTP 200, x-request-id: site-123')) as post, patch('builtins.print') as report:
                    self.assertEqual(site_submit.send_body('ab' * 16, 'owner', texts, b'body'), 11)
                    self.assertEqual(site_submit.send_body('cd' * 16, 'owner', texts, b'body'), 11)
                    self.assertEqual(post.call_count, 1)
                    self.assertEqual(len(site_submit.pending_attempts()), 1)
                    self.assertIn('x-request-id: site-123', site_submit.LOG.read_text())
                    self.assertFalse(any('PULL REQUEST' in call.args[0] for call in report.call_args_list))

    def test_success_records_receipt_and_clears_pending_attempt(self):
        path = 'proofs/mo-1.lean'
        response = dict(ok=True, mode='live', submission='s1', receipts=[dict(path=path, seq=42)])
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder)/'receipts.tsv'
            with patch('site_submit.PENDING', Path(folder)), patch('site_submit.LOG', log), \
                    patch('site_submit.post', return_value=(response, '')), patch('builtins.print'):
                self.assertEqual(site_submit.send_body('ab' * 16, 'owner', {path: PROOF.decode()}, b'body'), 0)
                self.assertEqual(site_submit.pending_attempts(), [])
            self.assertIn(f's1\t{path}\ttaken\treceipt 42', log.read_text())

    def test_invalid_or_duplicate_receipt_numbers_keep_attempt_pending(self):
        first = 'proofs/mo-1.lean'
        second = 'proofs/mo-2.lean'
        texts = {first: PROOF.decode(), second: PROOF.decode()}
        for value in (None, '42', True, 0, 42):
            response = dict(ok=True, mode='live', submission='s1',
                            receipts=[dict(path=first, seq=42), dict(path=second, seq=value)])
            with self.subTest(value=value), tempfile.TemporaryDirectory() as folder, \
                    patch('site_submit.PENDING', Path(folder)), \
                    patch('site_submit.LOG', Path(folder)/'receipts.tsv'), \
                    patch('site_submit.post', return_value=(response, 'HTTP 200')) as post, \
                    patch('builtins.print') as report:
                self.assertEqual(site_submit.send_body('ab' * 16, 'owner', texts, b'body'), 11)
                self.assertEqual([attempt for attempt, _ in site_submit.pending_attempts()], ['ab' * 16])
                self.assertIsNotNone(site_submit.site_post_cooldown(dt.datetime.now(dt.timezone.utc)))
                other = {'proofs/mo-3.lean': PROOF.decode()}
                self.assertEqual(site_submit.send_body('cd' * 16, 'owner', other, b'body'), 12)
                self.assertFalse(any('TAKEN' in call.args[0] for call in report.call_args_list))
                post.assert_called_once()


class PublishedLimits(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.path = 'proofs/mo-1.lean'
        (self.root/'proofs').mkdir()
        (self.root/self.path).write_bytes(PROOF)
        self.key = self.root/'key'
        self.key.touch()
        self.limits = dict(files=2, fileBytes=2_000_000, totalBytes=3_000_000,
                           manifestBytes=1000, bodyBytes=4_000_000)
        self.api = dict(enabled=True, mode='live', limits=self.limits)

    def run_cli(self, *args, lookup=None):
        with patch('site_submit.ROOT', self.root), patch('site_submit.PENDING', self.root/'pending'), \
                patch('sys.argv', ['site_submit.py', '--handle', 'owner', '--key', str(self.key), *args]), \
                patch('site_submit.sign', return_value='signature') as sign, \
                patch('site_submit.send_body', return_value=0) as send, \
                patch('site_submit.handle_of', side_effect=AssertionError), \
                patch('site_submit.curl', side_effect=lookup, return_value=subprocess.CompletedProcess(
                    [], 0, json.dumps(self.api)+'\n200')) as curl, patch('builtins.print') as output:
            try:
                site_submit.main()
            except SystemExit as result:
                code = result.code
            else:
                code = 0
            return code, curl, sign, send, ' '.join(str(c.args[0]) for c in output.call_args_list)

    def test_limit_lookup_is_read_only_without_a_key(self):
        self.key.unlink()
        code, curl, sign, send, out = self.run_cli('--limits')
        self.assertEqual(code, 0)
        self.assertIn('2000000', out)
        self.assertEqual(curl.call_count, 1)
        self.assertEqual(curl.call_args.args[-1], site_submit.SITE+'/api/submit')
        self.assertNotIn('--data-binary', curl.call_args.args)
        sign.assert_not_called()
        send.assert_not_called()

    def test_real_submission_follows_an_increase_in_the_file_limit(self):
        data = 'ℕ'.encode()*666666 + b'xx'
        (self.root/self.path).write_bytes(data)
        code, curl, sign, send, _ = self.run_cli(self.path)
        self.assertEqual(code, 0)
        self.assertEqual(curl.call_count, 1)
        sign.assert_called_once()
        send.assert_called_once()
        self.assertEqual(send.call_args.args[2][self.path].encode(), data)

    def test_smaller_limits_apply_to_each_part_before_sending(self):
        paths = [self.path, 'proofs/b.lean']
        (self.root/paths[1]).write_bytes(PROOF)
        for field, cap in [('files', 1), ('fileBytes', len(PROOF)-1), ('totalBytes', 2*len(PROOF)-1),
                           ('manifestBytes', 100), ('bodyBytes', 220)]:
            with self.subTest(field=field), patch.dict(self.limits, {field: cap}):
                code, curl, sign, send, _ = self.run_cli(*paths)
                self.assertEqual(code, 1)
                self.assertEqual(curl.call_count, 1)
                if field != 'bodyBytes':
                    sign.assert_not_called()
                send.assert_not_called()

    def test_limit_check_measures_the_encoded_json_including_escapes(self):
        data = ('-- ℕ "\n' * 24).encode()
        (self.root/self.path).write_bytes(data)
        code, _, _, send, _ = self.run_cli(self.path)
        self.assertEqual(code, 0)
        body = send.call_args.args[3]
        self.assertEqual(json.loads(body)['files'][self.path].encode(), data)
        for size, expected in [(len(body), 0), (len(body)-1, 1)]:
            with self.subTest(size=size), patch.dict(self.limits, bodyBytes=size):
                code, _, _, send, _ = self.run_cli(self.path)
                self.assertEqual(code, expected)
                self.assertEqual(send.call_count, int(expected == 0))

    def test_malformed_limits_do_not_start_a_submission(self):
        for bad in [None, [], {}, *[dict(self.limits, files=x) for x in [True, -3, 0, 1.0, '5']]]:
            with self.subTest(bad=bad), patch.dict(self.api, limits=bad):
                code, _, sign, send, _ = self.run_cli(self.path)
                self.assertEqual(code, 12)
                sign.assert_not_called()
                send.assert_not_called()

    def test_dry_run_never_requires_network(self):
        code, curl, sign, send, _ = self.run_cli('--dry-run', self.path)
        self.assertEqual(code, 0)
        curl.assert_not_called()
        sign.assert_called_once()
        send.assert_not_called()

    def test_existing_post_cooldown_does_not_trigger_a_limits_lookup(self):
        directory = self.root/'pending'
        directory.mkdir()
        site_submit.write_cooldown(directory/'retry-after', 300)
        code, curl, sign, send, _ = self.run_cli(self.path)
        self.assertEqual(code, 12)
        curl.assert_not_called()
        sign.assert_not_called()
        send.assert_not_called()

    def test_existing_pending_receipt_still_has_priority(self):
        directory = self.root/'pending'
        directory.mkdir()
        with patch('site_submit.PENDING', directory):
            record = site_submit.write_pending('ab'*16, 'owner', {self.path: PROOF.decode()})
        code, curl, sign, send, _ = self.run_cli(self.path)
        self.assertEqual(code, 11)
        self.assertTrue(record.is_file())
        curl.assert_not_called()
        sign.assert_not_called()
        send.assert_not_called()

    def test_busy_or_unavailable_lookup_never_records_an_attempt(self):
        def wait(*args, **kwargs):
            Path(args[args.index('--dump-header')+1]).write_text('HTTP/2 200\nRetry-After: 240\n\n')
            return subprocess.CompletedProcess([], 0, json.dumps(self.api)+'\n200')

        for lookup in (wait, [subprocess.TimeoutExpired('curl', 13)]):
            with self.subTest(lookup=lookup):
                code, curl, sign, send, _ = self.run_cli(self.path, lookup=lookup)
                self.assertEqual(code, 12)
                curl.assert_called_once()
                sign.assert_not_called()
                send.assert_not_called()
                self.assertEqual(list((self.root/'pending').glob('*.json')), [])
                code, curl, _, _, _ = self.run_cli(self.path)
                self.assertEqual(code, 12)
                curl.assert_not_called()
                (self.root/'pending'/'read-retry-after').unlink()


class AccountStatus(unittest.TestCase):
    def test_configured_handle_bypasses_github(self):
        for args, expected in (([], 'configured'), (['--handle', 'explicit'], 'explicit')):
            with self.subTest(args=args), patch.dict(site_submit.os.environ, LEFTTOSOLVE_HANDLE='configured'), \
                    patch('sys.argv', ['site_submit.py', '--status', *args]), \
                    patch('site_submit.handle_of') as github, patch('site_submit.status', return_value=0) as status:
                with self.assertRaises(SystemExit) as result:
                    site_submit.main()
                self.assertEqual(result.exception.code, 0)
                status.assert_called_once_with(expected)
                github.assert_not_called()

    def test_github_account_timeout_returns_without_an_exception(self):
        with patch('site_submit.subprocess.run', side_effect=subprocess.TimeoutExpired('gh', 10)):
            self.assertEqual(site_submit.handle_of(), '')

    def test_error_responses_cannot_look_like_empty_account_history(self):
        for result in (
            subprocess.CompletedProcess([], 22, '{"submissions": []}'),
            subprocess.CompletedProcess([], 0, '{}'),
            subprocess.CompletedProcess([], 0, '{"handle":"other","asOf":"now","submissions":[]}'),
            subprocess.TimeoutExpired('curl', 13),
        ):
            with self.subTest(result=result), patch('site_submit.curl') as curl, patch('builtins.print') as report:
                if isinstance(result, Exception):
                    curl.side_effect = result
                else:
                    curl.return_value = result
                self.assertEqual(site_submit.status('owner'), 1)
                self.assertIn('account history unavailable', report.call_args.args[0])

    def test_valid_empty_history_is_readable(self):
        response = '{"handle":"Owner","asOf":"now","submissions":[],"queue":{},"sentNow":{}}'
        with patch('site_submit.curl', return_value=subprocess.CompletedProcess([], 0, response)), patch('builtins.print'):
            self.assertEqual(site_submit.status('owner'), 0)


class Outcome(unittest.TestCase):
    PATHS = ['proofs/a.lean', 'proofs/b.lean', 'proofs/c.lean', 'proofs/d.lean']

    def test_a_live_answer_is_sorted_into_taken_waiting_and_pull_request(self):
        answer = dict(ok=True, mode='live', submission='s1', receipts=[dict(path='proofs/a.lean', seq=21000)], rejected=[
            dict(path='proofs/b.lean', reason='already_received', receipt=20999),
            dict(path='proofs/c.lean', reason='identical_to_a_queued_receipt', receipt=20337),
            dict(path='proofs/d.lean', reason='not_utf8')])
        taken, waiting, rest, live = site_submit.outcome(answer, self.PATHS)
        self.assertTrue(live)
        self.assertEqual(taken, {'proofs/a.lean': 'receipt 21000', 'proofs/b.lean': 'already_received (receipt 20999)'})
        self.assertEqual(waiting, {'proofs/c.lean': 20337})
        self.assertEqual(rest, {'proofs/d.lean': 'not_utf8'})

    def test_a_shadow_receipt_takes_nothing(self):
        answer = dict(ok=True, mode='shadow', submission='s1', receipts=[dict(path='proofs/a.lean', seq=5)])
        taken, waiting, rest, live = site_submit.outcome(answer, ['proofs/a.lean'])
        self.assertFalse(live)
        self.assertEqual((taken, waiting), ({}, {}))
        self.assertEqual(rest, {'proofs/a.lean': 'receipt 5 in shadow mode'})


class VerifyAttempt(unittest.TestCase):
    def test_receipt_number_is_only_a_hint_for_exact_attempt_verification(self):
        attempt, submission = 'ab' * 16, 'cd' * 12
        for data, expected in ((dict(seq=42, submission=f'/api/submissions/{submission}'), 0),
                               (dict(seq=42, submission=submission), 0),
                               (dict(seq=43, submission=submission), 11),
                               (dict(seq=42, submission='../wrong'), 11)):
            with self.subTest(data=data), tempfile.TemporaryDirectory() as folder, \
                    patch('site_submit.PENDING', Path(folder)), \
                    patch('site_submit.reconciliation_json', return_value=data) as lookup, \
                    patch('site_submit.verify_attempt', return_value=0) as verify, patch('builtins.print'):
                self.assertEqual(site_submit.verify_receipt(attempt, 42), expected)
                lookup.assert_called_once_with(f'{site_submit.SITE}/r/42', '--header', 'Accept: application/json')
                if expected == 0:
                    verify.assert_called_once_with(attempt, submission)
                else:
                    verify.assert_not_called()

    def test_exact_receipts_are_required_for_every_path(self):
        attempt, submission = 'ab' * 16, 'cd' * 12
        path, other = 'proofs/mo-1.lean', 'proofs/mo-2.lean'
        digest = hashlib.sha256(PROOF).hexdigest()
        receipt = dict(submission=submission, handle='owner', path=path, gitBlob=site_submit.blob_sha(PROOF),
                       sha256=digest, seq=42, state='queued')
        second = dict(receipt, path=other, seq=43)
        data = dict(id=submission, handle='OWNER', state='live', manifest=f'nonce {attempt}\n',
                    receipts=[receipt, second])
        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)):
            record = site_submit.write_pending(attempt, 'owner', {path: PROOF.decode(), other: PROOF.decode()})
            before = record.read_bytes()
            for payload, expected in (
                (data, 0),
                (dict(data, receipts=[receipt, dict(second, state='rejected')]), 10),
                (dict(data, receipts=[dict(second, state='rejected')]), 11),
                (dict(data, receipts=[receipt]), 11),
                (dict(data, receipts=[receipt, receipt, second]), 11),
                (dict(data, receipts=[receipt, dict(second, sha256='wrong')]), 11),
                (dict(data, receipts=[receipt, dict(second, gitBlob='wrong')]), 11),
                (dict(data, receipts=[receipt, dict(second, handle='rival')]), 11),
                (dict(data, manifest='nonce different'), 11),
                (dict(data, state='shadow'), 11),
                (None, 11),
            ):
                with self.subTest(payload=payload), \
                        patch('site_submit.reconciliation_json', return_value=payload) as lookup, patch('builtins.print'):
                    self.assertEqual(site_submit.verify_attempt(attempt, submission), expected)
                    lookup.assert_called_once_with(f'{site_submit.SITE}/api/submissions/{submission}')
                    self.assertEqual(record.read_bytes(), before)
            legacy = json.loads(before)
            del legacy['sha256']
            record.write_text(json.dumps(legacy))
            with patch('site_submit.reconciliation_json', return_value=data), \
                    patch('builtins.print'):
                self.assertEqual(site_submit.verify_attempt(attempt, submission), 0)

    def test_gateway_defers_reconciliation_reads_and_keeps_attempt(self):
        attempt, submission = 'ab' * 16, 'cd' * 12

        def gateway(*args, **kwargs):
            Path(args[args.index('--dump-header') + 1]).write_text(
                'HTTP/2 502\nRetry-After: 600\nX-Request-ID: read123\nSet-Cookie: private\n\n')
            return subprocess.CompletedProcess([], 0, 'Bad Gateway\n502')

        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)), \
                patch('site_submit.curl', side_effect=gateway) as curl, patch('builtins.print') as report:
            record = site_submit.write_pending(attempt, 'owner', {'proofs/mo-1.lean': PROOF.decode()})
            before = record.read_bytes()
            self.assertEqual(site_submit.verify_attempt(attempt, submission), 11)
            self.assertEqual(site_submit.verify_receipt(attempt, 42), 11)
            now = dt.datetime.now(dt.timezone.utc)
            self.assertIsNotNone(site_submit.read_cooldown(Path(folder)/'read-retry-after',
                                                          now + dt.timedelta(seconds=590)))
            self.assertIsNone(site_submit.site_post_cooldown(now))
            self.assertEqual(record.read_bytes(), before)
            output = ' '.join(call.args[0] for call in report.call_args_list)
            self.assertIn('x-request-id: read123', output)
            self.assertNotIn('private', output)
            curl.assert_called_once()

    def test_connection_failure_defers_reconciliation_only(self):
        failure = subprocess.CompletedProcess([], 7, '\n000')
        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)), \
                patch('site_submit.curl', return_value=failure) as curl, patch('builtins.print'):
            self.assertIsNone(site_submit.reconciliation_json('https://lefttosolve.com/api/receipt/42'))
            self.assertIsNone(site_submit.reconciliation_json('https://lefttosolve.com/api/receipt/42'))
            now = dt.datetime.now(dt.timezone.utc)
            self.assertIsNotNone(site_submit.site_reconciliation_cooldown(now))
            self.assertIsNone(site_submit.site_post_cooldown(now))
            curl.assert_called_once()

    def test_valid_receipt_hint_honors_retry_before_followup_verification(self):
        attempt, submission = 'ab' * 16, 'cd' * 12

        def hint(*args, **kwargs):
            Path(args[args.index('--dump-header') + 1]).write_text('HTTP/2 200\nRetry-After: 300\n\n')
            return subprocess.CompletedProcess([], 0, json.dumps({'seq': 42, 'submission': submission}) + '\n200')

        with tempfile.TemporaryDirectory() as folder, patch('site_submit.PENDING', Path(folder)), \
                patch('site_submit.curl', side_effect=hint) as curl, patch('builtins.print') as report:
            self.assertEqual(site_submit.verify_receipt(attempt, 42), 11)
            self.assertIn(f'--verify-attempt {attempt} {submission}',
                          ' '.join(call.args[0] for call in report.call_args_list))
            curl.assert_called_once()


if __name__ == '__main__':
    unittest.main()
