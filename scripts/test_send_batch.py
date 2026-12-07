"""No-network tests of the batch chooser."""
from pathlib import Path
from subprocess import CompletedProcess, TimeoutExpired
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import on_main
import send_batch

PROOF = b'theorem x : True := trivial\n'
BLOB = on_main.blob_id(PROOF)[:10]


def row(path, rivals='None recorded', head=None, receipt='31000'):
    return (path, receipt, head or f'`{BLOB}` (proof Git blob)', rivals)


class Prerequisite(unittest.TestCase):
    def test_each_kind_of_file_needs_its_parent_on_main(self):
        for path, need in (('proofs/mo-1.lean', 'statements/mo-1.lean'),
                           ('proofs/oeis-a1.R1.H2.lean', 'reductions/oeis-a1.R1.lean'),
                           ('proofs/oeis-a1.R1.H2.R1.H3.lean', 'reductions/oeis-a1.R1.H2.R1.lean'),
                           ('reductions/oeis-a1.R1.lean', 'statements/oeis-a1.lean'),
                           ('reductions/oeis-a1.R1.H2.R1.lean', 'reductions/oeis-a1.R1.lean')):
            self.assertEqual(send_batch.prerequisite(path), need)


class Rows(unittest.TestCase):
    def test_only_receipt_rows_of_the_waiting_table_are_read(self):
        plan = ('# Plan\n\n## Waiting on the platform\n\n| Problem | Pull request | Head | Refreshes | Rivals | Next |\n'
                '| [MO 1](proofs/mo-1.lean) | [Site receipt 31367](https://lefttosolve.com/r/31367) | `aa11bb22cc` (proof Git blob) | 0 | None recorded | wait |\n'
                '| [MO 2](proofs/mo-2.lean) | proof [#5](https://github.com/x/pull/5) | `bb` | 1 | None | wait |\n'
                '\n## Parked\n| [MO 3](proofs/mo-3.lean) | [Site receipt 9](https://lefttosolve.com/r/9) | `cc` | 0 | None | x |\n')
        self.assertEqual(send_batch.rows(plan),
                         [('proofs/mo-1.lean', '31367', '`aa11bb22cc` (proof Git blob)', 'None recorded')])


class Choosing(unittest.TestCase):
    def choose(self, rows, tree=(), statements=('statements/mo-1.lean',), sent=()):
        candidates, left = send_batch.screen_local(rows, set(sent), lambda path: PROOF)
        take, upstream_left = send_batch.choose_upstream(candidates, set(tree) | set(statements))
        return sorted(take), dict(left + upstream_left)

    def test_a_free_checked_unrivalled_file_goes_in(self):
        self.assertEqual(self.choose([row('proofs/mo-1.lean')]), (['proofs/mo-1.lean'], {}))

    def test_each_reason_to_leave_a_file_out(self):
        cases = [(dict(rows=[row('proofs/mo-1.lean', rivals='[#7](https://github.com/x/pull/7)')]), 'rival'),
                 (dict(rows=[row('proofs/mo-1.lean', rivals='Five verified open proofs')]), 'rival'),
                 (dict(rows=[row('proofs/mo-1.lean', head='`0000000000` (proof Git blob)')]), 'not the checked'),
                 (dict(rows=[row('proofs/mo-1.lean')], tree=['proofs/mo-1.lean']), 'main already has'),
                 (dict(rows=[row('proofs/mo-1.lean')], statements=[]), 'statements/mo-1.lean is not on main'),
                 (dict(rows=[row('proofs/a.R1.H1.lean')]), 'reductions/a.R1.lean is not on main'),
                 (dict(rows=[row('proofs/mo-1.lean')], sent=['proofs/mo-1.lean']), 'earlier batch')]
        for arguments, reason in cases:
            take, left = self.choose(**arguments)
            self.assertEqual(take, [], arguments)
            self.assertIn(reason, list(left.values())[0])

    def test_a_step_proof_goes_in_once_its_reduction_is_on_main(self):
        take, _ = self.choose([row('proofs/a.R1.H1.lean')], tree=['reductions/a.R1.lean'])
        self.assertEqual(take, ['proofs/a.R1.H1.lean'])

    def test_a_sha256_head_is_accepted_too(self):
        import hashlib
        head = f'`{hashlib.sha256(PROOF).hexdigest()[:16]}` (proof SHA-256)'
        self.assertEqual(self.choose([row('proofs/mo-1.lean', head=head)])[0], ['proofs/mo-1.lean'])


class Recovery(unittest.TestCase):
    def test_api_captures_response_headers_and_uses_shared_cooldown(self):
        result = CompletedProcess([], 1, 'HTTP/2.0 429 Too Many Requests\nRetry-After: 1800\n'
                                  'X-GitHub-Request-Id: request-1\n\n{}', 'gh: throttled')
        with patch.object(send_batch, 'throttle_deadline', return_value=0):
            with patch.object(send_batch, 'record_throttle') as cooldown:
                with patch.object(send_batch.subprocess, 'run', return_value=result) as run:
                    answer, problem = send_batch.api('user')
        self.assertIsNone(answer)
        self.assertIn('X-GitHub-Request-Id: request-1', problem)
        cooldown.assert_called_once_with(send_batch.THROTTLE, 1800)
        run.assert_called_once()


    def test_gateway_error_yields_without_retrying_or_marking_throttle(self):
        result = CompletedProcess([], 1, 'HTTP/2 502 Bad Gateway\nX-RateLimit-Remaining: 4999\n'
                                  'X-GitHub-Request-Id: request-2\n\n{}', 'gh: Bad Gateway')
        with patch.object(send_batch, 'throttle_deadline', return_value=0), patch.object(
            send_batch, 'record_throttle'
        ) as cooldown, patch.object(send_batch.subprocess, 'run', return_value=result) as run:
            answer, problem = send_batch.api('user')
        self.assertIsNone(answer)
        self.assertIn('X-GitHub-Request-Id: request-2', problem)
        cooldown.assert_not_called()
        run.assert_called_once()

    def test_api_honors_secondary_limit_reported_only_in_body(self):
        result = CompletedProcess([], 1, 'HTTP/2 403 Forbidden\r\n'
                                  'X-RateLimit-Remaining: 4999\r\n\r\n'
                                  '{"message":"You have exceeded a secondary rate limit."}',
                                  'gh: Forbidden (HTTP 403)')
        with (patch.object(send_batch, 'throttle_deadline', return_value=0),
              patch.object(send_batch, 'record_throttle') as cooldown,
              patch.object(send_batch.subprocess, 'run', return_value=result) as run):
            answer, problem = send_batch.api('user')
        self.assertIsNone(answer)
        self.assertIn('X-RateLimit-Remaining: 4999', problem)
        cooldown.assert_called_once_with(send_batch.THROTTLE, send_batch.GITHUB_THROTTLE_SECONDS)
        run.assert_called_once()

    def test_write_timeout_returns_without_retry(self):
        with patch.object(send_batch, 'throttle_deadline', return_value=0), patch.object(
            send_batch.subprocess, 'run', side_effect=TimeoutExpired('gh', 30)
        ) as run:
            self.assertEqual(send_batch.api('refs', {'sha': 'abc'}, 'POST'), (None, 'timeout'))
        run.assert_called_once()

    def test_write_timeout_keeps_partial_headers_and_defers(self):
        error = TimeoutExpired('gh', 30, output=(
            b'HTTP/2 502 Bad Gateway\r\nRetry-After: 1800\r\n'
            b'X-GitHub-Request-Id: partial-1\r\n\r\npartial body'))
        with (
            patch.object(send_batch, 'throttle_deadline', return_value=0),
            patch.object(send_batch, 'record_throttle') as cooldown,
            patch.object(send_batch.subprocess, 'run', side_effect=error) as run,
        ):
            answer, problem = send_batch.api('refs', {'sha': 'abc'}, 'POST')
        self.assertIsNone(answer)
        self.assertEqual(problem.splitlines(), [
            'timeout', 'HTTP/2 502 Bad Gateway', 'Retry-After: 1800',
            'X-GitHub-Request-Id: partial-1',
        ])
        cooldown.assert_called_once_with(send_batch.THROTTLE, 1800)
        run.assert_called_once()

    def test_failed_branch_write_is_recovered_by_reading_the_saved_head(self):
        path = 'proofs/mo-1.lean'
        pending = {'head': 'user:batch', 'commit': 'abc', 'revision': 'base', 'paths': [path]}
        with patch.object(send_batch, 'api', side_effect=[
            (None, 'HTTP 404'), (None, 'HTTP 502'),
            ({'object': {'sha': 'abc'}}, ''),
            ({'files': [{'filename': path}], 'ahead_by': 1, 'behind_by': 0}, ''),
        ]) as api:
            with self.assertRaisesRegex(SystemExit, 'Saved batch preserved'):
                send_batch.prepare_branch(pending)
            self.assertEqual(api.call_count, 2)
            send_batch.prepare_branch(pending)
        self.assertEqual([call.args[2] for call in api.call_args_list if len(call.args) > 2], ['POST'])

    def test_unavailable_branch_read_prevents_write(self):
        pending = {'head': 'user:batch', 'commit': 'abc'}
        with patch.object(send_batch, 'api', return_value=(None, 'HTTP 502')) as api:
            with self.assertRaisesRegex(SystemExit, 'Saved batch preserved'):
                send_batch.prepare_branch(pending)
        api.assert_called_once()

    def test_successful_response_can_exhaust_quota(self):
        result = CompletedProcess([], 0, 'HTTP/2 200 OK\nX-RateLimit-Remaining: 0\n'
                                  'X-RateLimit-Reset: 2200\n\n{"login": "user"}', '')
        with patch.object(send_batch.time, 'time', return_value=1000), patch.object(
            send_batch, 'throttle_deadline', return_value=0
        ), patch.object(send_batch, 'record_throttle') as cooldown, patch.object(
            send_batch.subprocess, 'run', return_value=result
        ):
            self.assertEqual(send_batch.api('user'), ({'login': 'user'}, ''))
        cooldown.assert_called_once_with(send_batch.THROTTLE, 1200)

    def test_failed_head_read_prevents_create(self):
        pending = {'head': 'user:batch', 'commit': 'abc', 'paths': []}
        with patch.object(send_batch, 'api', return_value=(None, 'HTTP 502')) as api:
            with self.assertRaisesRegex(SystemExit, 'outcome unverified'):
                send_batch.open_batch(pending)
        self.assertEqual(api.call_count, 1)
        self.assertIn('state=all', api.call_args.args[0])

    def test_create_502_reconciles_exact_head(self):
        pending = {'head': 'user:batch', 'commit': 'abc', 'paths': [], 'title': 'batch', 'body': ''}
        wrong = {'number': 8, 'head': {'label': 'user:batch', 'sha': 'wrong'}, 'base': {'ref': 'main'}}
        match = {**wrong, 'number': 9, 'head': {'label': 'user:batch', 'sha': 'abc'}}
        with patch.object(send_batch, 'api', side_effect=[([], ''), (None, 'HTTP 502'), ([wrong, match], '')]):
            with patch.object(send_batch, 'record_batch') as record:
                send_batch.open_batch(pending)
        record.assert_called_once_with(pending, 9)

    def test_rate_limit_stops_reconciliation_until_next_run(self):
        pending = {'head': 'user:batch', 'commit': 'abc', 'paths': [], 'title': 'batch', 'body': ''}
        with patch.object(send_batch, 'api', side_effect=[([], ''), (None, 'HTTP 429 retry-after: 120')]) as api:
            with self.assertRaisesRegex(SystemExit, 'retry-after: 120'):
                send_batch.open_batch(pending)
        self.assertEqual(api.call_count, 2)

    def test_local_rejections_skip_all_network_reads(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'PLAN.md').write_text('')
            with patch.object(send_batch, 'ROOT', root), patch.object(
                send_batch, 'PENDING', root/'pending.json'
            ), patch.object(send_batch, 'RECORD', root/'BATCHED.md'), patch.object(
                send_batch, 'screen_local', return_value=({}, [('proofs/a.lean', 'earlier rival')])
            ), patch.object(send_batch.sys, 'argv', ['send_batch.py']), patch.object(send_batch, 'api') as api:
                send_batch.main()
        api.assert_not_called()

    def test_pinned_local_tree_avoids_github_folder_read(self):
        revision = 'a' * 40
        requested = {'proofs/a.lean', 'proofs/b.lean'}
        with patch.object(on_main, 'snapshot_tree', return_value={'proofs/a.lean': 'blob'}) as tree:
            with patch.object(send_batch, 'api') as api:
                self.assertEqual(send_batch.paths_on_main(revision, 'proofs', requested, 'clone'),
                                 ({'proofs/a.lean'}, set()))
        api.assert_not_called()
        tree.assert_called_once_with('clone', revision, ('proofs',))

    def test_exact_fallback_preserves_known_paths_if_throttled(self):
        a, b, c = ('proofs/'+name+'.lean' for name in ('a', 'b', 'c'))
        with patch.object(send_batch, 'api', side_effect=[
            ({'truncated': True, 'tree': []}, ''), ({'path': a, 'type': 'file'}, ''),
            (None, 'timeout\nHTTP/2 502 Bad Gateway\nX-GitHub-Request-Id: ABC')
        ]) as api:
            self.assertEqual(send_batch.paths_on_main('abc', 'proofs', {a, b, c}), ({a}, {b, c}))
        self.assertTrue(api.call_args.args[0].endswith(f'{b}?ref=abc'))

    def test_gateway_error_on_tree_does_not_fan_out(self):
        requested = {'proofs/a.lean', 'proofs/b.lean'}
        with patch.object(send_batch, 'api', return_value=(None, 'HTTP 502')) as api:
            self.assertEqual(send_batch.paths_on_main('abc', 'proofs', requested), (set(), requested))
        api.assert_called_once_with(f'repos/{send_batch.UPSTREAM}/git/trees/abc:proofs', timeout=15)

    def test_single_path_goes_directly_to_contents(self):
        path = 'proofs/a.lean'
        with patch.object(send_batch, 'api', return_value=(None, 'HTTP 404')) as api:
            self.assertEqual(send_batch.paths_on_main('abc', 'proofs', {path}), (set(), set()))
        api.assert_called_once_with(f'repos/{send_batch.UPSTREAM}/contents/{path}?ref=abc', timeout=10)


if __name__ == '__main__':
    unittest.main()
