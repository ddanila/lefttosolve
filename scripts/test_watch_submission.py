"""No-network tests of the generic submission watcher's decisions."""
import datetime as dt
from email.utils import formatdate
import fcntl
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from watch_submission import (Watcher, is_stale, merger_rejection, pr_outcome, pr_title, qualifies_shorter,
                              required_paths, sha, strip_lean, target_state)

OK = sha(b'expected')


class CheckerAdmission(unittest.TestCase):
    def test_watcher_finds_the_cached_pinned_toolchain_without_elan(self):
        with TemporaryDirectory() as directory:
            home = Path(directory)
            fc = home / 'fc'
            fc.mkdir()
            (fc / 'lean-toolchain').write_text('leanprover/lean4:v4.33.1\n')
            bin_dir = home / '.cache/lefttosolve-lean/lean-4.33.1-linux/bin'
            bin_dir.mkdir(parents=True)
            for name in ('lean', 'lake'):
                tool = bin_dir / name
                tool.touch()
                tool.chmod(0o755)
            args = SimpleNamespace(id='mo-example', proof='proofs/mo-example.lean',
                                   statement=None, body=None, catalog_problem=False,
                                   refresh_stale=False, file_now=False, fork_branch=None,
                                   upstream_reference=None, days=1, statement_pr=None, fc=fc)
            with patch.object(Path, 'home', return_value=home), patch.dict(os.environ, PATH=''):
                watcher = Watcher(args)
            self.assertEqual(watcher.env['PATH'].split(os.pathsep)[0], str(bin_dir))

    def test_watchers_sharing_a_checkout_do_not_build_concurrently(self):
        watcher = Watcher.__new__(Watcher)
        watcher.run_official_check = Mock(return_value=(True, {'verdict': 'accepted'}))
        with TemporaryDirectory() as directory:
            watcher.fc = Path(directory)
            with (watcher.fc / '.oma-checker.lock').open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                accepted, verdict = watcher.official_check()
                self.assertFalse(accepted)
                self.assertEqual(verdict['verdict'], 'deferred')
                watcher.run_official_check.assert_not_called()
            self.assertEqual(watcher.official_check(), (True, {'verdict': 'accepted'}))

    def test_memory_admission_refusal_is_deferred_and_clears_stale_verdict(self):
        watcher = Watcher.__new__(Watcher)
        watcher.proof = 'proofs/example.lean'
        watcher.proof_src = Mock()
        watcher.proof_src.read_bytes.return_value = b'proof'
        with TemporaryDirectory() as directory:
            watcher.fc = watcher.state = Path(directory)
            watcher.check_workspace = Mock(return_value=watcher.state)
            (watcher.state / 'data').mkdir()
            (watcher.state / 'data/catalog.json').write_text('{"meta": {"upstreamCommit": "fc-pin"}}')
            report = watcher.state / 'proof-check.json'
            report.write_text('{"verdict": "accepted"}')
            watcher.run = Mock(side_effect=[
                subprocess.CompletedProcess([], 0, 'fc-pin\n', ''),
                subprocess.CompletedProcess([], 75, '', 'capped.sh: not started. Low memory.\n'),
                subprocess.CompletedProcess([], 0, 'tools-tree\n', ''),
            ])
            accepted, verdict = watcher.official_check()
            self.assertFalse(accepted)
            self.assertEqual(verdict, {'verdict': 'deferred', 'reason': 'capped.sh: not started. Low memory.'})
            self.assertFalse(report.exists())
            command = watcher.run.call_args_list[1].args[0]
            self.assertTrue(command[0].endswith('/scripts/capped.sh'))


class ReductionSubmission(unittest.TestCase):
    def setUp(self):
        self.watcher = Watcher.__new__(Watcher)
        self.watcher.is_reduction = True
        self.watcher.target = 'oeis-a350400.R1.H1'
        self.watcher.proof = 'reductions/oeis-a350400.R1.H1.R1.lean'
        self.watcher.statement, self.watcher.reduction = required_paths(self.watcher.target)
        self.watcher.proof_src = Mock()
        self.watcher.proof_src.read_bytes.return_value = b'expected'
        self.watcher.statement_src = None
        self.watcher.catalog_problem = False
        self.watcher.our_len = Mock(return_value=100)
        self.files = {self.watcher.statement: b'statement'}
        self.watcher.git_show = self.files.get

    def test_waits_for_the_parent_reduction(self):
        self.assertEqual(self.watcher.observe()[0], 'waiting_for_reduction')
        self.files[self.watcher.reduction] = b'parent'
        self.assertTrue(self.watcher.observe()[0].startswith('ready'))

    def test_refuses_to_replace_an_existing_reduction(self):
        self.files[self.watcher.proof] = b'other'
        self.assertEqual(self.watcher.observe()[0], 'reduction_id_taken')
        self.files[self.watcher.proof] = b'expected'
        self.assertEqual(self.watcher.observe()[0], 'identical_on_main')

    def test_skips_a_parent_that_already_has_a_proof(self):
        self.files[f'proofs/{self.watcher.target}.lean'] = b'parent proof'
        self.assertEqual(self.watcher.observe()[0], 'target_already_proved')


class SubmissionRecovery(unittest.TestCase):
    def test_reconcile_records_exact_created_pr_without_a_write(self):
        for state, phase in (('OPEN', 'proof_submitted'), ('MERGED', 'merged')):
            with self.subTest(state=state):
                url = 'https://github.com/lefttosolve2/open-math-agents/pull/42'
                proof = 'proofs/oeis-a1.lean'
                watcher = self.creating([
                    (0, json.dumps({'login': 'owner'})),
                    (0, json.dumps([{'number': 42, 'head': {'sha': 'checked'}}])),
                    (0, json.dumps({
                        'number': 42, 'url': url, 'headRefOid': 'checked', 'baseRefName': 'main',
                        'author': {'login': 'owner'}, 'files': [{'path': proof}], 'state': state,
                    })),
                ])
                watcher.proof = proof
                status = watcher.state/'status.json'
                status.write_text(json.dumps({'phase': 'submitting', 'branch': 'oma/proof', 'head': 'checked'}))
                self.assertEqual(watcher.reconcile(), 0)
                self.assertEqual(json.loads(status.read_text())['url'], url)
                self.assertEqual(json.loads(status.read_text())['phase'], phase)
                self.assertEqual([call.args[0][:3] for call in watcher.run.call_args_list],
                                 [['gh', 'api', 'user'], ['gh', 'api', '--include'], ['gh', 'pr', 'view']])
                self.assertIn('GET', watcher.run.call_args_list[1].args[0])

    def test_reconcile_preserves_an_empty_or_unavailable_lookup(self):
        for response, code in (((0, '[]'), 1), ((1, 'HTTP 502 Bad Gateway'), 2)):
            with self.subTest(response=response):
                watcher = self.creating([(0, json.dumps({'login': 'owner'})), response])
                status = watcher.state/'status.json'
                original = json.dumps({'phase': 'submitting', 'branch': 'oma/proof', 'head': 'checked'})
                status.write_text(original)
                self.assertEqual(watcher.reconcile(), code)
                self.assertEqual(status.read_text(), original)
                self.assertEqual(watcher.run.call_count, 2)

    def test_git_show_preserves_statement_line_endings(self):
        watcher = Watcher.__new__(Watcher)
        raw = b'import Mathlib\nend Example\r\n'
        watcher.run = Mock(return_value=subprocess.CompletedProcess([], 0, raw, b''))
        self.assertEqual(watcher.git_show('statements/mo-210266.lean'), raw)
        self.assertFalse(watcher.run.call_args.kwargs['text'])

    def test_only_a_pull_request_with_the_pushed_head_is_recovered(self):
        watcher = self.creating([])
        entries = [dict(number=11, head=dict(sha='old')), dict(number=12, head=dict(sha='new'))]
        watcher.run = Mock(return_value=subprocess.CompletedProcess([], 0, json.dumps(entries), ''))
        self.assertEqual(watcher.lookup_created_pr('oma/proof', 'new'), (True, 12, 0))
        self.assertEqual(watcher.lookup_created_pr('oma/proof', 'missing'), (True, None, 0))
        args = watcher.run.call_args.args[0]
        self.assertIn('head=owner:oma/proof', args)
        self.assertIn('base=main', args)

    def creating(self, answers):
        """A watcher whose gh calls return the given (exit, stdout) answers in order."""
        import tempfile
        from pathlib import Path
        import watch_submission
        watcher = Watcher.__new__(Watcher)
        watcher.login, watcher.id = 'owner', 'oeis-a1'
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        watcher.state = Path(directory.name)/'watcher'
        watcher.state.mkdir()
        watcher.platform = watcher.state/'platform'
        watcher.run = Mock(side_effect=[subprocess.CompletedProcess([], code, out, '') for code, out in answers])
        self.addCleanup(setattr, watch_submission.time, 'sleep', watch_submission.time.sleep)
        clock = [1_000_000]
        self.addCleanup(setattr, watch_submission.time, 'time', watch_submission.time.time)
        watch_submission.time.time = lambda: clock[0]
        self.sleep = watch_submission.time.sleep = Mock(
            side_effect=lambda seconds: clock.__setitem__(0, clock[0] + seconds)
        )
        return watcher

    def test_existing_pr_lookup_retries_gateway_errors_and_malformed_output(self):
        watcher = self.creating([(1, 'HTTP 502'), (0, '{}'), (0, '[]')])
        self.assertEqual(watcher.wait_for_open_prs(float('inf')), [])
        self.assertEqual([call.args for call in self.sleep.call_args_list], [(120,), (120,)])
        self.assertTrue(all(call.args[0][:3] == ['gh', 'pr', 'list']
                            for call in watcher.run.call_args_list))

    def test_existing_pr_lookup_honors_shared_throttle_and_deadline(self):
        watcher = self.creating([(1, 'HTTP 429\nRetry-After: 1800')])
        self.assertIsNone(watcher.wait_for_open_prs(1_000_300))
        self.sleep.assert_called_once_with(300)
        watcher.run.assert_called_once()
        info = json.loads((watcher.state/'status.json').read_text())
        self.assertEqual(info['phase'], 'waiting_for_network')
        self.assertEqual(dt.datetime.fromisoformat(info['next_retry_utc']).timestamp(), 1_000_300)

    def test_creation_is_retried_until_github_answers(self):
        none, bad = (0, '[]'), (1, 'HTTP 502')
        watcher = self.creating([none, bad, none, none, bad, none, (0, '77\n')])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', pause=0), 77)
        commands = [call.args[0][:3] for call in watcher.run.call_args_list]
        self.assertEqual(commands[1][:2], ['gh', 'api'])       # REST first
        self.assertEqual(commands[4], ['gh', 'pr', 'create'])  # then GraphQL
        self.assertIn('attempt 3', (watcher.state/'submit-private.log').read_text())

    def test_a_pull_request_created_despite_the_error_is_found_and_not_filed_twice(self):
        found = (0, json.dumps([dict(number=12, head=dict(sha='new'))]))
        watcher = self.creating([(0, '[]'), (1, 'HTTP 502'), found])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', pause=0), 12)
        self.assertEqual(watcher.run.call_count, 3)
        self.sleep.assert_not_called()

    def test_internal_server_error_is_reconciled_without_waiting(self):
        found = (0, json.dumps([dict(number=12, head=dict(sha='new'))]))
        watcher = self.creating([(0, '[]'), (1, 'HTTP/2.0 500 Internal Server Error'), found])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt'), 12)
        self.sleep.assert_not_called()

    def test_creation_retries_after_a_timed_out_request(self):
        watcher = self.creating([])
        watcher.run.side_effect = [
            subprocess.CompletedProcess([], 0, '[]', ''),
            subprocess.TimeoutExpired('gh api', 30),
            subprocess.CompletedProcess([], 0, '[]', ''),
            subprocess.CompletedProcess([], 0, '[]', ''),
            subprocess.CompletedProcess([], 0, 'https://github.com/owner/open-math-agents/pull/77', ''),
        ]
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', pause=0), 77)
        self.assertIn('timed out', (watcher.state/'submit-private.log').read_text())

    def test_creation_waits_for_a_readable_head_lookup_before_retrying(self):
        watcher = self.creating([
            (0, '[]'), (1, 'HTTP 502'), (0, 'null'), (1, 'HTTP 429'),
            (0, json.dumps([dict(number=77, head=dict(sha='new'))])),
        ])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', pause=0), 77)
        methods = [args[args.index('--method') + 1] for (args,), _ in watcher.run.call_args_list]
        self.assertEqual(methods, ['GET', 'POST', 'GET', 'GET', 'GET'])

    def test_gateway_backoff_increases_and_is_bounded(self):
        from unittest.mock import patch
        watcher = self.creating([(0, '[]'), (1, 'HTTP 502'), (0, '[]')]
                                + [(0, '[]'), (1, 'HTTP 502')] * 3 + [(0, '[]')])
        with patch('watch_submission.random.uniform', return_value=1):
            watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=4)
        self.assertEqual([call.args[0] for call in self.sleep.call_args_list], [600, 1200, 1800, 1800])
        status = json.loads((watcher.state/'status.json').read_text())
        self.assertIn('HTTP 502', status['reason'])
        self.assertEqual(dt.datetime.fromisoformat(status['next_retry_utc']).timestamp(),
                         1_000_000 + 600 + 1200 + 1800 + 1800)

    def test_graphql_server_error_keeps_backoff_between_rest_gateway_errors(self):
        from unittest.mock import patch
        watcher = self.creating([
            (0, '[]'), (1, 'HTTP 502'), (0, '[]'),
            (0, '[]'), (1, 'GraphQL: Something went wrong while executing your query'),
            (0, '[]'), (1, 'HTTP/2 502 Bad Gateway'), (0, '[]'),
        ])
        with patch('watch_submission.random.uniform', return_value=1):
            self.assertIsNone(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=3))
        self.assertEqual([call.args[0] for call in self.sleep.call_args_list], [600, 1200, 1800])

    def test_scan_throttle_delays_watcher_before_its_first_lookup(self):
        import watch_submission
        watcher = self.creating([(0, '[]'), (0, '77')])
        watch_submission.record_throttle(watcher.state.parent/watch_submission.GITHUB_THROTTLE, 1200)
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=1), 77)
        self.sleep.assert_called_once_with(1200)
        self.assertEqual(watcher.run.call_count, 2)

    def test_retry_after_is_shared_with_other_watchers(self):
        import watch_submission
        watcher = self.creating([
            (0, '[]'), (1, 'HTTP 429\nRetry-After: 1200\n'), (0, '[]'),
        ])
        self.assertIsNone(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=1))
        self.sleep.assert_called_once_with(1200)
        gate = watcher.state.parent/'pr-create.lock'
        gate.write_text(str(watch_submission.time.time() + 90))
        watcher.run.side_effect = [
            subprocess.CompletedProcess([], 0, '[]', ''),
            subprocess.CompletedProcess([], 0, 'HTTP/2 201\n\n77\n', ''),
        ]
        self.sleep.reset_mock()
        self.assertEqual(watcher.create_pr('oma/other', 'new', 'title', 'body.txt', attempts=1), 77)
        self.sleep.assert_called_once_with(90)

    def test_throttled_lookup_shares_cooldown_without_creating(self):
        import watch_submission
        found = json.dumps([dict(number=77, head=dict(sha='new'))])
        watcher = self.creating([
            (1, 'HTTP/2.0 429\r\nRetry-After: 2400\r\n\r\n{}'),
            (0, f'HTTP/2.0 200\r\n\r\n{found}'),
        ])
        log = watcher.state/'submit-private.log'
        log.write_text('prior run\n')
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt'), 77)
        self.sleep.assert_called_once_with(2400)
        self.assertEqual(float((watcher.state.parent/'pr-create.lock').read_text()),
                         watch_submission.time.time())
        self.assertTrue(all('GET' in call.args[0] for call in watcher.run.call_args_list))
        self.assertTrue(log.read_text().startswith('prior run\n'))
        self.assertIn('Retry-After: 2400', log.read_text())

    def test_gateway_retry_date_delays_reconciliation_and_shares_cooldown(self):
        from watch_submission import GITHUB_THROTTLE, throttle_deadline
        deadline = 1_002_400
        found = json.dumps([dict(number=77, head=dict(sha='new'))])
        watcher = self.creating([
            (0, '[]'),
            (1, f'HTTP/2 502\r\nRetry-After: {formatdate(deadline, usegmt=True)}\r\n\r\n'),
            (0, found),
        ])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=1), 77)
        self.sleep.assert_called_once_with(2400)
        self.assertEqual(throttle_deadline(watcher.state.parent/GITHUB_THROTTLE), deadline)
        methods = [args[args.index('--method') + 1] for (args,), _ in watcher.run.call_args_list]
        self.assertEqual(methods, ['GET', 'POST', 'GET'])

    def test_malformed_retry_headers_do_not_abort_reconciliation(self):
        found = json.dumps([dict(number=77, head=dict(sha='new'))])
        impossible = '9' * 400
        watcher = self.creating([
            (0, '[]'),
            (1, f'HTTP/2 502\nRetry-After: {impossible}\n'
                f'X-RateLimit-Remaining: 0\nX-RateLimit-Reset: {impossible}\n'
                'Retry-After: 2400\n'),
            (0, found),
        ])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=1), 77)
        self.sleep.assert_called_once_with(2400)
        methods = [args[args.index('--method') + 1] for (args,), _ in watcher.run.call_args_list]
        self.assertEqual(methods, ['GET', 'POST', 'GET'])

    def test_throttle_during_early_reconciliation_sets_shared_cooldown(self):
        found = json.dumps([dict(number=77, head=dict(sha='new'))])
        watcher = self.creating([
            (0, '[]'), (1, 'HTTP 502'),
            (1, 'HTTP/2 429\nRetry-After: 2400\n\n{}'),
            (0, found),
        ])
        self.assertEqual(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt'), 77)
        self.sleep.assert_called_once_with(2400)
        methods = [args[args.index('--method') + 1] for (args,), _ in watcher.run.call_args_list]
        self.assertEqual(methods, ['GET', 'POST', 'GET', 'GET'])

    def test_creation_gives_up_after_the_last_attempt(self):
        watcher = self.creating([(0, '[]'), (1, 'HTTP 502'), (0, '[]'),
                                 (0, '[]'), (1, 'HTTP 502'), (0, '[]')])
        self.assertIsNone(watcher.create_pr('oma/proof', 'new', 'title', 'body.txt', attempts=2, pause=0))

    def test_uncertain_push_requires_exact_remote_ref(self):
        ref = 'refs/heads/oma/proof'
        for remote_head in ('expected', 'other'):
            with self.subTest(remote_head=remote_head):
                watcher = Watcher.__new__(Watcher)
                push_error = subprocess.TimeoutExpired('git push', 900)
                watcher.run = Mock(side_effect=[
                    push_error, subprocess.CompletedProcess([], 0, f'{remote_head}\t{ref}\n', ''),
                ])
                if remote_head == 'expected':
                    watcher.push_checked_branch('oma/proof', 'expected')
                else:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        watcher.push_checked_branch('oma/proof', 'expected')
                watcher.run.assert_called_with(
                    ['git', 'ls-remote', '--exit-code', 'origin', ref], required=False, timeout=30)

    def test_existing_fork_branch_is_filed_only_with_exact_proof(self):
        for blob, fallback in (('checked', None), ('checked', 'local'), ('checked', 'api'), ('checked', 'retry'), ('different', None)):
            with self.subTest(blob=blob, fallback=fallback):
                proof = 'proofs/oeis-a1.lean'
                pr = dict(number=77, headRefOid='head', files=[dict(path=proof)],
                          baseRefName='main', author=dict(login='owner'))
                verification = [(0, json.dumps(pr))]
                if fallback:
                    metadata = dict(number=77, html_url='https://example.test/pull/77',
                                    head=dict(sha='head'), user=dict(login='owner'),
                                    base=dict(ref='main', sha='new-upstream'), changed_files=1)
                    verification = [(1, 'HTTP 502'), (0, json.dumps(metadata))]
                    if fallback == 'retry':
                        verification = [(1, 'HTTP 502'), (1, 'HTTP 502'), (0, json.dumps(pr))]
                    elif fallback == 'api':
                        verification.append((0, json.dumps([dict(filename=proof)])))
                    else:
                        verification.extend([(0, 'new-base'), (0, proof)])
                base_result = [] if fallback == 'api' else [(0, 'base')]
                watcher = self.creating([(0, ''), (0, 'head'), (0, 'upstream'), *base_result,
                                         (0, proof), (0, blob), (0, 'checked'), *verification])
                watcher.fork_branch = 'oma/existing'
                watcher.upstream_reference = watcher.state
                watcher.proof, watcher.proof_src = proof, watcher.state/'Proof.lean'
                watcher.create_pr = Mock(return_value=77)
                watcher.body = Mock(return_value='Proof')
                if fallback == 'api':
                    watcher.fork_merge_base = Mock(side_effect=['base', subprocess.TimeoutExpired('git fetch', 60)])
                if blob == 'checked':
                    self.assertTrue(watcher.submit(dict(our_len=100)).endswith('/77'))
                    watcher.create_pr.assert_called_once()
                    self.assertEqual(watcher.create_pr.call_args.args[:2], ('oma/existing', 'head'))
                    if fallback == 'retry':
                        self.sleep.assert_called_once_with(15)
                    self.assertFalse(any(call.args[0][:2] == ['git', 'push']
                                         for call in watcher.run.call_args_list))
                else:
                    with self.assertRaisesRegex(AssertionError, 'bytes differ'):
                        watcher.submit(dict(our_len=100))
                    watcher.create_pr.assert_not_called()


    def test_merge_base_loads_the_exact_checked_commit_if_neither_checkout_has_it(self):
        watcher = self.creating([(1, ''), (1, ''), (0, ''), (0, ''), (0, 'base\n')])
        watcher.upstream_reference = watcher.state/'reference'
        self.assertEqual(watcher.fork_merge_base('upstream', 'head'), 'base')
        cached_reference, cached_platform, shallow_path, fetch, retried = watcher.run.call_args_list
        self.assertEqual(cached_reference.kwargs['cwd'], watcher.upstream_reference)
        self.assertEqual(cached_platform.kwargs['cwd'], watcher.platform)
        self.assertEqual(shallow_path.args[0][-1], 'shallow')
        self.assertEqual(fetch.args[0][:5],
                         ['git', 'fetch', '--no-tags', '--no-write-fetch-head', '--filter=blob:none'])
        self.assertEqual(fetch.args[0][-1], 'upstream')
        self.assertEqual(retried.args[0],
                         ['git', '--no-lazy-fetch', 'merge-base', 'upstream', 'head'])

    def test_merge_base_reuses_reference_shallow_boundary_in_private_checkout(self):
        watcher = self.creating([])
        watcher.upstream_reference = watcher.state/'reference'
        shallow = watcher.state/'shallow'
        shallow.write_text('a' * 40 + '\n')
        watcher.run.side_effect = [
            subprocess.CompletedProcess([], 128, ''),
            subprocess.CompletedProcess([], 128, ''),
            subprocess.CompletedProcess([], 0, str(shallow) + '\n'),
            subprocess.CompletedProcess([], 0, 'base\n'),
        ]
        self.assertEqual(watcher.fork_merge_base('upstream', 'head'), 'base')
        self.assertEqual(watcher.run.call_args.args[0],
                         ['env', f'GIT_SHALLOW_FILE={shallow}', 'git', '--no-lazy-fetch',
                          'merge-base', 'upstream', 'head'])

    def test_reference_fetch_checks_remote_head_before_reusing_objects(self):
        head = 'a' * 40
        watcher = self.creating([(0, head), (0, ''), (0, '')])
        watcher.upstream_reference = True
        self.assertTrue(watcher.fetch())
        commands = [call.args[0] for call in watcher.run.call_args_list]
        self.assertEqual(commands[0][:2], ['gh', 'api'])
        self.assertEqual(commands[1], ['git', '--no-lazy-fetch', 'cat-file', '-e', f'{head}^{{commit}}'])
        self.assertEqual(commands[2], ['git', 'update-ref', 'refs/remotes/upstream/main', head])

    def test_reference_fetch_falls_back_when_remote_head_is_missing_locally(self):
        watcher = self.creating([(0, 'a' * 40), (1, ''), (0, '')])
        watcher.upstream_reference = True
        self.assertTrue(watcher.fetch())
        self.assertEqual(watcher.run.call_args.args[0],
                         ['git', 'fetch', '--no-tags', '--filter=blob:none', 'upstream', 'main'])

    def test_reference_fetch_reuses_native_head_during_api_outage(self):
        head = 'b' * 40
        watcher = self.creating([(1, 'HTTP 502'), (0, f'{head}\trefs/heads/main\n'), (0, ''), (0, '')])
        watcher.upstream_reference = True
        self.assertTrue(watcher.fetch())
        calls = watcher.run.call_args_list
        self.assertEqual(calls[1].args[0], ['git', 'ls-remote', '--exit-code', 'upstream', 'refs/heads/main'])
        self.assertEqual(calls[2].args[0], ['git', '--no-lazy-fetch', 'cat-file', '-e', f'{head}^{{commit}}'])
        self.assertEqual(calls[3].args[0], ['git', 'update-ref', 'refs/remotes/upstream/main', head])
        self.assertEqual(len(calls), 4)


    def test_standalone_reference_fetch_pins_shallow_upstream_main(self):
        watcher = self.creating([(0, 'a' * 40), (1, ''), (0, '')])
        watcher.upstream_reference = True
        self.assertTrue(watcher.fetch(check_only=True))
        watcher.run.assert_called_with(
            ['git', 'fetch', '--no-tags', '--filter=blob:none', '--depth=1', '--refmap=',
             'upstream', '+refs/heads/main:refs/remotes/upstream/main'],
            required=False, timeout=60,
        )

    def test_post_check_refresh_retries_network_failures(self):
        watcher = self.creating([])
        watcher.fetch = Mock(side_effect=[False, subprocess.TimeoutExpired('git fetch', 30), True])
        self.assertTrue(watcher.fetch_after_check(float('inf')))
        self.assertEqual(watcher.fetch.call_count, 3)


class Paths(unittest.TestCase):
    def test_plain_problem_needs_its_statement(self):
        self.assertEqual(required_paths('oeis-a387171'), ('statements/oeis-a387171.lean', None))

    def test_step_needs_its_reduction(self):
        self.assertEqual(required_paths('oeis-a334502.R1.H2'),
                         ('statements/oeis-a334502.lean', 'reductions/oeis-a334502.R1.lean'))

    def test_nested_step(self):
        self.assertEqual(required_paths('oeis-a1.R1.H2.R1.H3')[1], 'reductions/oeis-a1.R1.H2.R1.lean')


class Target(unittest.TestCase):
    def test_missing_statement_waits(self):
        self.assertEqual(target_state(None, OK, True, True, None, 100), 'waiting_for_statement')

    def test_catalog_problem_needs_no_statement(self):
        self.assertEqual(target_state(None, None, False, True, None, 100), 'ready')

    def test_missing_reduction_waits(self):
        self.assertEqual(target_state(b'expected', OK, True, False, None, 100), 'waiting_for_reduction')

    def test_changed_statement_stops(self):
        self.assertEqual(target_state(b'other', OK, True, True, None, 100), 'statement_changed')

    def test_any_statement_accepted_without_a_pin(self):
        self.assertEqual(target_state(b'other', None, True, True, None, 100), 'ready')

    def test_exact_statement_is_ready(self):
        self.assertEqual(target_state(b'expected', OK, True, True, None, 100), 'ready')

    def test_existing_proof_stops_unless_ours_is_shorter(self):
        self.assertEqual(target_state(b'expected', OK, True, True, 1000, 990), 'already_proved')
        self.assertEqual(target_state(b'expected', OK, True, True, 1000, 900), 'ready_replacement')


class Shorter(unittest.TestCase):
    def test_needs_five_percent_and_twenty_characters(self):
        self.assertTrue(qualifies_shorter(1000, 950))
        self.assertFalse(qualifies_shorter(1000, 951))
        self.assertFalse(qualifies_shorter(100, 90))   # 10% but only 10 characters
        self.assertTrue(qualifies_shorter(29196, 21570))

    def test_counting_ignores_comments_and_spaces(self):
        self.assertEqual(strip_lean('a  b -- note\n/- x /- y -/ z -/ c\n'), 'abc')

    def test_title(self):
        self.assertEqual(pr_title('oeis-a1', None, 10), 'oeis-a1')
        self.assertEqual(pr_title('oeis-a1', 1000, 655), 'oeis-a1: shorter proof (34.5%)')


def bot(body, at='2026-11-29T10:00:00Z', login='lefttosolve-merger'):
    return dict(author={'login': login}, body=body, createdAt=at)


class Outcome(unittest.TestCase):
    def test_pending(self):
        self.assertEqual(pr_outcome(dict(state='OPEN', comments=[], statusCheckRollup=[])), (None, None))

    def test_merged_wins_over_bot_messages(self):
        info = dict(mergedAt='2026-11-29', comments=[bot('Not merged: already on main')])
        self.assertIsNone(merger_rejection(info))
        self.assertEqual(pr_outcome(info)[0], 'merged')

    def test_rival_first(self):
        info = dict(state='OPEN', comments=[bot('Not merged: `proofs/x.lean` is already on main')])
        self.assertEqual(pr_outcome(info)[0], 'rival_merged_first')

    def test_a_push_after_the_rejection_answers_it(self):
        info = dict(state='OPEN', statusCheckRollup=[], comments=[bot('Not merged: already on main')],
                    commits=[dict(committedDate='2026-11-29T10:05:00Z')])
        self.assertEqual(pr_outcome(info), (None, None))
        info['commits'] = [dict(committedDate='2026-11-29T09:00:00Z')]
        self.assertEqual(pr_outcome(info)[0], 'rival_merged_first')

    def test_other_rejection(self):
        self.assertEqual(pr_outcome(dict(state='OPEN', comments=[bot('Not merged: not shorter')]))[0], 'declined')

    def test_a_stranger_cannot_reject(self):
        info = dict(state='OPEN', comments=[bot('Not merged: x', login='someone')], statusCheckRollup=[])
        self.assertEqual(pr_outcome(info), (None, None))

    def test_ci_failure(self):
        info = dict(state='OPEN', comments=[], statusCheckRollup=[dict(conclusion='FAILURE')])
        self.assertEqual(pr_outcome(info)[0], 'ci_failed')

    def test_closed(self):
        self.assertEqual(pr_outcome(dict(state='CLOSED', comments=[], statusCheckRollup=[]))[0], 'closed')


class Stale(unittest.TestCase):
    at = dt.datetime(2026, 11, 29, 17, 0, tzinfo=dt.timezone.utc)

    def info(self, pushed, **more):
        return dict(createdAt=pushed, commits=[dict(committedDate=pushed)], comments=[], statusCheckRollup=[], **more)

    def test_untouched_for_two_hours(self):
        self.assertTrue(is_stale(self.info('2026-11-29T14:00:00Z'), self.at))

    def test_an_old_commit_in_a_new_pull_request_is_not_stale(self):
        info = self.info('2026-11-29T10:00:00Z')
        info['createdAt'] = '2026-11-29T16:00:00Z'
        self.assertFalse(is_stale(info, self.at))

    def test_recent_push_is_not_stale(self):
        self.assertFalse(is_stale(self.info('2026-11-29T16:00:00Z'), self.at))

    def test_a_ci_result_is_not_stale(self):
        info = self.info('2026-11-29T10:00:00Z')
        info['statusCheckRollup'] = [dict(conclusion='SUCCESS')]
        self.assertFalse(is_stale(info, self.at))

    def test_a_recent_bot_comment_resets_the_clock(self):
        info = self.info('2026-11-29T10:00:00Z')
        info['comments'] = [bot('ACCEPTED by the Lean checker', at='2026-11-29T16:30:00Z')]
        self.assertFalse(is_stale(info, self.at))


if __name__ == '__main__':
    unittest.main()
