"""No-network tests of the status report's decisions."""
import datetime as dt
import fcntl
import json
import os
import time
from subprocess import CompletedProcess, TimeoutExpired
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import patch

import status

UTC = dt.timezone.utc
NOON = dt.datetime(2026, 12, 2, 14, 0, tzinfo=UTC)
BOX = '**A1 — proving.** Started: 2026-12-02 00:00 UTC. Box ends: 2026-12-03 00:00 UTC. '


def plan(in_progress='Nothing.', parked=''):
    return ('# Plan\n\n## Waiting on the platform\n\nrows\n\n## In progress\n\n'+in_progress
            + '\n\n### Candidates with active work\n\n| A9 | x |\n\n## Parked\n\n| Problem | What | Obstacle |\n'
            + '| --- | --- | --- |\n'+parked+'\n## Skipped\n\n| [A7](problems/a7/README.md) | x |\n')


class FrontierHistoryTests(unittest.TestCase):
    def test_frontier_only_reads_merges_without_inspecting_filings(self):
        recent = dt.datetime.now(UTC).isoformat()
        merged = [dict(number=123, mergedAt=recent, createdAt=recent)]
        with (TemporaryDirectory() as directory,
              patch.object(status, 'HISTORY', Path(directory) / 'frontier.jsonl'),
              patch.object(status, 'gh', return_value=merged) as gh):
            report = status.collect(frontier_only=True)
            self.assertEqual(status.frontier_history()[-1][1], 123)
        gh.assert_called_once()
        self.assertIn('merged', gh.call_args.args)
        self.assertEqual(report['platform']['frontier'], 123)
        self.assertFalse(report['open_reachable'])
        self.assertFalse(status.incomplete_queue(report))

    def test_frontier_only_without_an_observation_is_incomplete(self):
        with patch.object(status, 'gh', return_value=[]):
            report = status.collect(frontier_only=True)
        self.assertTrue(status.incomplete_queue(report))

    def test_frontier_survives_timeout_after_merge_lookup(self):
        recent = dt.datetime.now(UTC).isoformat()
        merged = [dict(number=123, mergedAt=recent, createdAt=recent)]
        with (TemporaryDirectory() as directory,
              patch.object(status, 'HISTORY', Path(directory) / 'frontier.jsonl'),
              patch.object(status, 'gh', side_effect=[merged, TimeoutExpired('gh', 1)]),
              patch.object(status, 'watcher_statuses', return_value=[])):
            with self.assertRaises(TimeoutExpired):
                status.collect()
            local = status.local_snapshot(NOON, [], [], {})
        self.assertEqual(local['saved_frontier']['number'], 123)
        with patch('builtins.print') as output:
            status.show_saved_frontier(local)
        output.assert_called_once_with(
            f"PR QUEUE: saved merge frontier about #123 (observed {local['saved_frontier']['at']}).")

    def test_shared_api_deadline_is_visible_during_longer_scan_cooldown(self):
        now = NOON.timestamp()
        with (patch.object(status.time, 'time', return_value=now),
              patch.object(status, 'throttle_deadline',
                           side_effect=lambda path: {status.SCAN_COOLDOWN: now + 30,
                                                     status.SCAN_FAILURE: now}.get(path, 0)),
              patch.object(status, 'watcher_statuses', return_value=[])):
            local = status.local_snapshot(NOON, [], [], {})
        self.assertIn('incomplete live scan', local['queue_cooldown'])
        self.assertEqual(local['github_retry_utc'], '2026-12-02T14:00:30+00:00')
        with patch('builtins.print') as output:
            status.show_cooldowns(local)
        output.assert_any_call('GITHUB API: shared cooldown until 2026-12-02T14:00:30+00:00.')

    def test_interrupted_history_line_does_not_hide_the_next_observation(self):
        with TemporaryDirectory() as directory, patch.object(
                status, 'HISTORY', Path(directory) / 'frontier.jsonl'):
            status.HISTORY.write_text('{"at": "2026-12-02T13:00:00+00:00", "frontier": 100}\n{"at":')
            self.assertEqual(status.merge_rate(123, NOON), (23, 'measured over the last 1.0 hours'))
            self.assertEqual(status.frontier_history()[-1], (NOON, 123))


class ResearchNoteTests(unittest.TestCase):
    def test_a_few_screen_entries_are_fine_and_a_stream_of_them_is_flagged(self):
        self.assertEqual(status.research_note_actions(12), [])
        self.assertIn('RESEARCH OUTSIDE A TIME BOX: 40 commits', status.research_note_actions(40)[0])

    def test_candidate_commits_ignore_deletion_only_changes(self):
        log = "#\n\n0\t2\tCANDIDATES.md\n#\n\n3\t1\tCANDIDATES.md\n#\n\n1\t0\tCANDIDATES.md\n"
        with patch.object(status.subprocess, 'run', return_value=CompletedProcess([], 0, stdout=log)):
            self.assertEqual(status.candidate_commits(), 2)



class GroupActionTests(unittest.TestCase):
    def test_identical_details_are_merged_and_order_is_kept(self):
        due = 'The scheduled check is due. Verify it'
        actions = ['READY QUEUE EMPTY: screen leads', f'CHECK FILING a: {due}', f'CHECK FILING MO 1: {due}',
                   'CHECK FILING b: other detail', f'CHECK FILING c.R1: {due}']
        self.assertEqual(status.group_actions(actions), [
            'READY QUEUE EMPTY: screen leads',
            f'CHECK FILING (3): a, MO 1, c.R1: {due}',
            'CHECK FILING b: other detail'])

    def test_pairs_stay_separate(self):
        actions = ['FILE NOW a: go', 'FILE NOW b: go']
        self.assertEqual(status.group_actions(actions), actions)


class PlanLogTests(unittest.TestCase):
    def test_one_state_paragraph_is_fine_and_a_log_is_flagged(self):
        state = '## Waiting\n\nAt 19:39 UTC the merger was near #1.\n\n| a | b |\n'
        self.assertEqual(status.plan_log_actions(state), [])
        log = state + ''.join(f'\nAt 0{i}:00 UTC an audit found nothing.\n' for i in range(4))
        self.assertIn('5 TIMESTAMPED AUDIT PARAGRAPHS', status.plan_log_actions(log)[0])


class CandidateCommitTests(unittest.TestCase):
    def test_a_commit_adding_to_either_file_counts_once(self):
        log = '#\n\n5\t0\tCANDIDATES.md\n3\t0\tCANDIDATES-notes.md\n#\n\n0\t9\tCANDIDATES.md\n#\n\n2\t0\tCANDIDATES-notes.md\n'
        self.assertEqual(status.count_adding_commits(log), 2)


class CandidateFileTests(unittest.TestCase):
    QUEUE = '# Q\n\n## Ready\n\n| Problem | Claim |\n| --- | --- |\n{}\n## Leads to screen\n\n| Problem | Claim |\n| --- | --- |\n| MO 1 | x |\n'

    def test_a_short_queue_with_a_ready_row_is_fine(self):
        self.assertEqual(status.candidate_file_actions(self.QUEUE.format('| A1 | y |')), [])

    def test_an_empty_ready_table_is_flagged(self):
        self.assertIn('READY QUEUE EMPTY', status.candidate_file_actions(self.QUEUE.format(''))[0])

    def test_due_lead_is_named_after_its_github_cooldown(self):
        text = self.QUEUE.format('').replace('| MO 1 | x |',
            '| MO 1 | Next check via GitHub. Next check at 2026-12-02 14:01 UTC. |')
        retry = NOON + dt.timedelta(minutes=5)
        [deferred] = status.candidate_file_actions(text, at=NOON + dt.timedelta(minutes=2),
                                                   github_retry=retry)
        self.assertIn('READY QUEUE EMPTY', deferred)
        self.assertEqual(status.candidate_file_actions(text, at=retry, github_retry=retry), [
            'SCREEN LEAD MO 1: finish the scheduled check in CANDIDATES.md',
        ])

    def test_a_large_file_is_flagged(self):
        text = self.QUEUE.format('| A1 | y |') + 'x' * 200_000
        self.assertIn('CANDIDATES.md IS 200 KB', status.candidate_file_actions(text)[0])


class ParkedWorkTests(unittest.TestCase):
    GROUPS = ('### Earlier review\n\n| [A4](problems/a4/README.md) | x | y |\n\n'
              '### Other parked proofs\n\n- [A5](problems/a5/README.md) remains open.\n')

    def test_parked_groups_include_all_subheadings_but_exclude_skipped(self):
        work = {name: (3, True, 63) for name in ('a4', 'a5', 'a7')}
        [untracked] = status.unboxed_actions(plan(parked=self.GROUPS), work)
        self.assertIn('NO TIME BOX on a7', untracked)

    def test_prior_parked_file_uses_the_same_subheadings(self):
        parked = '## Parked\n\n' + self.GROUPS
        recent = '#proof-commit\nproblems/a5/Proof.lean\nproblems/a7/Proof.lean\n'
        with patch.object(status.subprocess, 'run', side_effect=[
                CompletedProcess([], 0, stdout=recent),
                CompletedProcess([], 0, stdout='<!-- filing-inventory -->'),
                CompletedProcess([], 0, stdout=parked),
        ]) as run:
            [action] = status.parked_actions(plan(parked=self.GROUPS))
            self.assertIn('STOP work on a5', action)
            self.assertEqual(run.call_args.args[0], ['git', 'show', 'proof-commit^:PARKED.md'])

    def test_final_proof_commit_can_park_the_problem(self):
        parked = '## Parked\n\n| [Test](problems/test/README.md) | Done for now |'
        recent = '#proof-commit\nproblems/test/Proof.lean\n'
        for prior, expected in (('## In progress\n', False), (parked, True)):
            with self.subTest(already_parked=expected), patch.object(
                    status.subprocess, 'run', side_effect=[
                        CompletedProcess([], 0, stdout=recent),
                        CompletedProcess([], 0, stdout=prior),
                    ]) as run:
                self.assertEqual(bool(status.parked_actions(parked)), expected)
                self.assertEqual(run.call_args.args[0], ['git', 'show', 'proof-commit^:PLAN.md'])


class OfflineWorkTests(unittest.TestCase):
    def test_reports_readiness_and_missing_cache_without_network(self):
        text = plan("- Offline action: Read the pinned reduction.\n- Offline inputs: `cache.lean`")
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            self.assertEqual(status.offline_work(text)['missing'], ['cache.lean'])
            self.assertFalse(status.offline_work(text)['ready'])
            (Path(directory) / 'cache.lean').touch()
            self.assertEqual(status.offline_work(text), dict(
                action='Read the pinned reduction.', inputs=['cache.lean'], missing=[], tools=[], missing_tools=[], ready=True))
        self.assertFalse(status.offline_work(plan())['ready'])

    def test_standing_fallback_is_checked_even_when_active_action_is_ready(self):
        active = '- Offline action: Check the active proof.\n- Offline inputs: `active.lean`'
        fallback = '\n## Offline fallback\n\n- Offline action: Screen leads.\n- Offline inputs: `leads.md`'
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            (Path(directory) / 'active.lean').touch()
            text = plan(active) + fallback
            self.assertTrue(status.offline_work(text)['ready'])
            self.assertEqual(status.offline_work(text, ('Offline fallback',))['missing'], ['leads.md'])

    def test_selects_first_ready_action_without_borrowing_another_actions_inputs(self):
        text = plan("- Offline action: Unspecified inputs.\n"
                    "- Offline action: Read the pinned reduction.\n- Offline inputs: `cache.lean`\n"
                    "- Offline action: Run the local check.\n- Offline inputs: `check.py`")
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            (Path(directory) / 'check.py').touch()
            self.assertEqual(status.offline_work(text), dict(
                action='Run the local check.', inputs=['check.py'], missing=[], tools=[], missing_tools=[], ready=True))
            (Path(directory) / 'cache.lean').touch()
            self.assertEqual(status.offline_work(text)['action'], 'Read the pinned reduction.')


    def test_standing_fallback_survives_replacing_the_active_entry(self):
        active = "- Offline action: Check the active proof.\n- Offline inputs: `proof.lean`"
        fallback = "\n## Offline fallback\n\n- Offline action: Screen cached leads.\n- Offline inputs: `leads.md`\n"
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            root = Path(directory)
            (root / 'leads.md').touch()
            self.assertEqual(status.offline_work(plan(active) + fallback)['action'], 'Screen cached leads.')
            self.assertEqual(status.offline_work(plan() + fallback)['action'], 'Screen cached leads.')
            (root / 'proof.lean').touch()
            self.assertEqual(status.offline_work(plan(active) + fallback)['action'], 'Check the active proof.')

    def test_missing_tool_selects_fallback_and_explains_unavailable_action(self):
        active = ('- Offline action: Check the active proof.\n- Offline inputs: `proof.lean`\n'
                  '- Offline tools: `lean`')
        fallback = '\n## Offline fallback\n\n- Offline action: Read the proof.\n- Offline inputs: `proof.lean`'
        with (TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)),
              patch.object(status, 'find_tool', return_value=None)):
            (Path(directory) / 'proof.lean').touch()
            text = plan(active) + fallback
            self.assertEqual(status.offline_work(text)['action'], 'Read the proof.')
            report = status.offline_report(text)
            self.assertEqual(report['offline_work'], report['offline_fallback'])
            unavailable = report['offline_active']
            self.assertEqual(unavailable['missing_tools'], ['lean'])
            self.assertFalse(unavailable['ready'])
            with patch('builtins.print') as output:
                status.show_offline_report(report)
            self.assertEqual([call.args[0] for call in output.call_args_list], [
                'OFFLINE WORK: Read the proof.',
                'OFFLINE ACTIVE: missing executables: lean',
            ])

    def test_cold_checkout_reports_runnable_fallback_command(self):
        active = '- Offline action: Read the cache.\n- Offline inputs: `.oma/cache.json`'
        fallback = ('\n## Offline fallback\n\n- Offline action: Read the witness.\n'
                    '- Offline inputs: `witness.txt`\n- Offline command: `cat witness.txt`')
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            (Path(directory) / 'witness.txt').touch()
            report = status.offline_report(plan(active) + fallback)
            self.assertEqual(report['offline_work']['command'], 'cat witness.txt')
            self.assertEqual(report['offline_active']['missing'], ['.oma/cache.json'])
            with patch('builtins.print') as output:
                status.show_offline_report(report)
            output.assert_any_call('  cat witness.txt')

    def test_offline_action_uses_executable_from_pinned_cache(self):
        text = plan('- Offline action: Check the active proof.\n- Offline inputs: `proof.lean`\n'
                    '- Offline tools: `lake`')
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'proof.lean').touch()
            pin = root / 'lean-toolchain'
            pin.write_text('leanprover/lean4:v4.33.1\n')
            lake = root / '.cache/lefttosolve-lean/lean-4.33.1-linux/bin/lake'
            lake.parent.mkdir(parents=True)
            lake.touch()
            with (patch.object(status, 'ROOT', root), patch.object(Path, 'home', return_value=root),
                  patch.dict(os.environ, {'PATH': ''})):
                self.assertFalse(status.offline_work(text)['ready'])
                lake.chmod(0o700)
                self.assertTrue(status.offline_work(text)['ready'])
                pin.write_text('leanprover/lean4:v4.33.2\n')
                self.assertFalse(status.offline_work(text)['ready'])

    def test_sections_cannot_supply_each_others_inputs(self):
        text = plan('- Offline action: Check the proof.')
        text += '\n## Offline fallback\n\n- Offline inputs: `proof.lean`\n'
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            (Path(directory) / 'proof.lean').touch()
            self.assertFalse(status.offline_work(text)['ready'])


class QueueScan(unittest.TestCase):
    def test_timed_out_read_leaves_budget_for_other_queries(self):
        responses = [TimeoutExpired('gh', 10), CompletedProcess([], 0, '[]', '')]
        with patch.object(status, 'SCAN_THROTTLED', Event()), patch.object(
                status.subprocess, 'run', side_effect=responses) as run:
            self.assertIsNone(status.gh('api', 'slow'))
            run.assert_called_once_with(['gh', 'api', 'slow'], capture_output=True, text=True, timeout=10)
            self.assertEqual(status.gh('api', 'next'), [])

    def test_timeout_and_graphql_server_error_stop_live_scan_without_shared_cooldown(self):
        for error in (TimeoutExpired('gh', 10), CompletedProcess(
                [], 1, '', 'GraphQL: Something went wrong while executing your query')):
            with self.subTest(error=error), patch.multiple(
                    status, SCAN_THROTTLED=Event(), SCAN_GATEWAY_FAILURE=Event(),
                    LIVE_COLLECTOR=True), patch.object(
                    status.subprocess, 'run', side_effect=[error]) as run, patch.object(
                    status, 'throttle_deadline', return_value=0), patch.object(
                    status, 'record_throttle') as record:
                self.assertIsNone(status.gh('api', 'first'))
                self.assertIsNone(status.gh('api', 'second'))
                self.assertTrue(status.SCAN_GATEWAY_FAILURE.is_set())
                self.assertFalse(status.SCAN_THROTTLED.is_set())
                run.assert_called_once()
                record.assert_not_called()

    def test_timeout_honors_retry_after_from_partial_gateway_response(self):
        error = TimeoutExpired('gh', 10, output=b'HTTP/2 502\r\nRetry-After: 120\r\n')
        with patch.multiple(status, SCAN_THROTTLED=Event(), SCAN_GATEWAY_FAILURE=Event(),
                            LIVE_COLLECTOR=True), patch.object(
                status.subprocess, 'run', side_effect=error) as run, patch.object(
                status, 'throttle_deadline', return_value=0), patch.object(
                status, 'record_throttle') as record:
            self.assertIsNone(status.gh('api', 'first'))
            self.assertIsNone(status.gh('api', 'second'))
            run.assert_called_once()
            record.assert_called_once_with(status.SCAN_COOLDOWN, 120)

    def test_explicit_throttle_stops_subsequent_requests_in_the_scan(self):
        for error in ('HTTP 429', 'HTTP 403: secondary rate limit', 'heavy server load'):
            with self.subTest(error=error), patch.object(status, 'SCAN_THROTTLED', Event()), patch.object(
                    status.subprocess, 'run', return_value=CompletedProcess([], 1, '', error)) as run:
                self.assertIsNone(status.gh('api', 'first'))
                self.assertIsNone(status.gh('api', 'second'))
                self.assertEqual(status.fork_heads([{
                    'number': 1, 'headRepositoryOwner': {'login': 'owner'},
                    'headRepository': {'name': 'fork'}, 'headRefName': 'branch',
                }]), {})
                self.assertEqual(run.call_count, 1)

    def test_gateway_failure_does_not_count_as_explicit_throttling(self):
        responses = [CompletedProcess([], 1, '', 'HTTP 502'), CompletedProcess([], 0, '[]', '')]
        with patch.object(status, 'SCAN_THROTTLED', Event()), patch.object(
                status.subprocess, 'run', side_effect=responses) as run:
            self.assertIsNone(status.gh('api', 'first'))
            self.assertEqual(run.call_count, 1)
            self.assertEqual(status.gh('api', 'second'), [])

    def test_gateway_failure_stops_broad_scan_without_sharing_throttle(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            gateway = CompletedProcess([], 1, '', 'gh: Bad Gateway (HTTP 502)\n'
                                       'X-GitHub-Request-Id: ABCD\n'
                                       'X-RateLimit-Remaining: 4593\nSet-Cookie: private')
            with patch.multiple(status, SCAN_THROTTLED=Event(), SCAN_GATEWAY_FAILURE=Event(),
                                LIVE_COLLECTOR=True, SCAN_COOLDOWN=root/'throttled',
                                SCAN_LOCK=root/'scan.lock', SCAN_FAILURE=root/'failed'):
                def collect(_seconds):
                    with (patch.object(status.subprocess, 'run', return_value=gateway) as run,
                          patch.object(status.sys.stderr, 'write') as diagnostic):
                        self.assertIsNone(status.gh('api', 'first'))
                        self.assertIsNone(status.gh('api', 'second'))
                        run.assert_called_once()
                        report = ''.join(call.args[0] for call in diagnostic.call_args_list)
                        self.assertIn('gh api first: gateway or server failure, HTTP 502', report)
                        self.assertIn('x-github-request-id=ABCD', report)
                        self.assertIn('x-ratelimit-remaining=4593', report)
                        self.assertNotIn('private', report)
                    return {'open_reachable': True, 'open': [],
                            'queue_gateway_failure': status.SCAN_GATEWAY_FAILURE.is_set()}, None

                with patch.object(status, 'run_collector', side_effect=collect) as run:
                    result, error = status.bounded_collect(1)
                    self.assertIsNone(error)
                    self.assertTrue(status.incomplete_queue(result))
                    self.assertIn('incomplete live scan', status.bounded_collect(1)[1])
                    run.assert_called_once()
                self.assertFalse(status.SCAN_THROTTLED.is_set())
                self.assertIsNone(status.queue_cooldown(include_scan_failure=False))

    def test_unreachable_frontier_defers_full_scan_even_with_readable_open_prs(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            partial = {'platform': {'reachable': False}, 'open_reachable': True, 'open': []}
            with patch.multiple(status, SCAN_COOLDOWN=root/'throttled', SCAN_LOCK=root/'scan.lock',
                                SCAN_FAILURE=root/'failed'), patch.object(
                    status, 'run_collector', return_value=(partial, None)) as run:
                self.assertEqual(status.bounded_collect(1), (partial, None))
                self.assertIn('incomplete live scan', status.bounded_collect(1)[1])
                run.assert_called_once()

    def test_throttle_persists_across_scans_until_cooldown_expires(self):
        with TemporaryDirectory() as directory:
            cooldown = Path(directory)/'throttled'
            lock = Path(directory)/'scan.lock'
            with patch.multiple(status, SCAN_THROTTLED=Event(), SCAN_COOLDOWN=cooldown,
                                SCAN_LOCK=lock, LIVE_COLLECTOR=True), patch.object(
                    status.subprocess, 'run', return_value=CompletedProcess([], 1, '', 'HTTP 429')):
                self.assertIsNone(status.gh('api', 'first'))
            with patch.multiple(status, SCAN_COOLDOWN=cooldown, SCAN_LOCK=lock,
                                SCAN_FAILURE=Path(directory)/'failed'), patch.object(
                    status, 'run_collector', return_value=({'open_reachable': True, 'open': []}, None)) as run:
                self.assertIn('deferred after a shared GitHub cooldown', status.bounded_collect(1)[1])
                run.assert_not_called()
                os.utime(cooldown, (0, 0))
                self.assertEqual(status.bounded_collect(1), ({'open_reachable': True, 'open': []}, None))

    def test_watcher_cooldown_defers_scan_and_preserves_longer_deadline(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            marker = root/status.GITHUB_THROTTLE
            status.record_throttle(marker, 2400)
            deadline = status.throttle_deadline(marker)
            status.record_throttle(marker, 900)
            self.assertEqual(status.throttle_deadline(marker), deadline)
            with patch.multiple(status, SCAN_COOLDOWN=marker, SCAN_LOCK=root/'scan.lock',
                                SCAN_FAILURE=root/'failed'), patch.object(status, 'run_collector') as run:
                self.assertIn('deferred after a shared GitHub cooldown', status.bounded_collect(1)[1])
                run.assert_not_called()

    def test_failed_scan_defers_the_next_live_scan_until_cooldown_expires(self):
        with TemporaryDirectory() as directory:
            failure = Path(directory)/'failed'
            with patch.multiple(status, SCAN_FAILURE=failure, SCAN_LOCK=Path(directory)/'scan.lock',
                                SCAN_COOLDOWN=Path(directory)/'throttled'), patch.object(
                    status, 'run_collector', side_effect=[(None, 'timed out'), ({'open_reachable': True, 'open': []}, None)]) as run:
                self.assertEqual(status.bounded_collect(1), (None, 'timed out'))
                self.assertIn('deferred after an unsuccessful or incomplete live scan until', status.bounded_collect(1)[1])
                self.assertIsNone(status.queue_cooldown(include_scan_failure=False))
                status.record_throttle(status.SCAN_COOLDOWN, 1800)
                self.assertIn('shared GitHub cooldown', status.queue_cooldown(include_scan_failure=False))
                status.SCAN_COOLDOWN.unlink()
                run.assert_called_once_with(1)
                os.utime(failure, (0, 0))
                self.assertEqual(status.bounded_collect(1), ({'open_reachable': True, 'open': []}, None))

    def test_repeated_full_scan_failures_back_off_and_success_resets(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            failure = root/'failed'
            with patch.multiple(status, SCAN_FAILURE=failure, FRONTIER_FAILURE=root/'frontier-failed',
                                SCAN_LOCK=root/'scan.lock', SCAN_COOLDOWN=root/'throttled'), patch.object(
                    status, 'run_collector', return_value=(None, 'timed out')) as run:
                for delay in (120, 240, 480, 900, 900):
                    self.assertEqual(status.bounded_collect(1), (None, 'timed out'))
                    self.assertEqual(status.scan_failure_delay(failure), delay)
                    self.assertIsNone(status.queue_cooldown(frontier_only=True))
                    self.assertIsNone(status.queue_cooldown(include_scan_failure=False))
                    expired = time.time() - delay - 1
                    os.utime(failure, (expired, expired))
                run.return_value = ({'open_reachable': True, 'open': []}, None)
                status.bounded_collect(1)
                self.assertFalse(failure.exists())
                run.return_value = (None, 'timed out')
                status.bounded_collect(1)
                self.assertEqual(status.scan_failure_delay(failure), 120)

    def test_frontier_lookup_has_its_own_failure_cooldown(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.multiple(status, SCAN_FAILURE=root/'failed', FRONTIER_FAILURE=root/'frontier-failed',
                                SCAN_LOCK=root/'scan.lock', SCAN_COOLDOWN=root/'throttled'), patch.object(
                    status, 'run_collector', return_value=(None, 'timed out')) as run:
                self.assertEqual(status.bounded_collect(1), (None, 'timed out'))
                self.assertEqual(status.bounded_collect(1, frontier_only=True), (None, 'timed out'))
                run.assert_called_with(1, frontier_only=True)
                os.utime(status.SCAN_FAILURE, (0, 0))
                self.assertIn('incomplete frontier lookup', status.bounded_collect(1)[1])
                self.assertIn('incomplete frontier lookup', status.bounded_collect(1, frontier_only=True)[1])
                self.assertIsNone(status.queue_cooldown(include_scan_failure=False))
                self.assertEqual(run.call_count, 2)
                os.utime(status.FRONTIER_FAILURE, (0, 0))
                status.record_throttle(status.SCAN_COOLDOWN, 1800)
                self.assertIn('shared GitHub cooldown', status.bounded_collect(1, frontier_only=True)[1])
                self.assertEqual(run.call_count, 2)

    def test_gateway_failure_during_full_scan_frontier_defers_both_modes(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            partial = {'open_reachable': False, 'open': [], 'queue_gateway_failure': True,
                       'frontier_gateway_failure': True}
            with patch.multiple(status, SCAN_FAILURE=root/'failed', FRONTIER_FAILURE=root/'frontier-failed',
                                SCAN_LOCK=root/'scan.lock', SCAN_COOLDOWN=root/'throttled'), patch.object(
                    status, 'run_collector', return_value=(partial, None)) as run:
                self.assertEqual(status.bounded_collect(1), (partial, None))
                for frontier_only in (False, True):
                    self.assertIn('incomplete frontier lookup',
                                  status.bounded_collect(1, frontier_only=frontier_only)[1])
                self.assertIsNone(status.github_retry_utc())
                run.assert_called_once()

    def test_incomplete_scan_preserves_results_and_defers_the_next_scan(self):
        partial = dict(open_reachable=True, open=[dict(rivals_unreadable=True)], do_now=['local action'])
        with TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.multiple(status, SCAN_FAILURE=root/'failed', SCAN_LOCK=root/'scan.lock',
                                SCAN_COOLDOWN=root/'throttled'), patch.object(
                    status, 'run_collector', return_value=(partial, None)) as run:
                self.assertEqual(status.bounded_collect(1), (partial, None))
                self.assertIn('incomplete live scan', status.bounded_collect(1)[1])
                run.assert_called_once_with(1)

    def test_concurrent_scan_returns_without_waiting(self):
        with TemporaryDirectory() as directory:
            lock = Path(directory)/'scan.lock'
            with lock.open('a') as active, patch.object(status, 'SCAN_LOCK', lock), patch.object(
                    status, 'run_collector') as run:
                fcntl.flock(active, fcntl.LOCK_EX)
                self.assertIn('already running', status.bounded_collect(1)[1])
                run.assert_not_called()

    def test_collector_failure_returns_a_degraded_status(self):
        for code, output, error in (
            (124, '', 'timed out'),
            (1, '', 'failed (exit 1)'),
            (0, '{', 'returned unreadable data'),
            (0, '{}', 'returned unreadable data'),
        ):
            with self.subTest(code=code, output=output):
                with patch('status.subprocess.run') as run:
                    run.return_value.returncode = code
                    run.return_value.stdout = output
                    self.assertEqual(status.run_collector(1), (None, error))


class ReadPullRequest(unittest.TestCase):
    def test_gateway_failure_or_timeout_does_not_trigger_split_queries(self):
        for response in (CompletedProcess([], 1, '', 'HTTP 502 Bad Gateway'), TimeoutExpired('gh', 10)):
            with self.subTest(response=response), patch.object(status, 'SCAN_THROTTLED', Event()), patch.object(
                    status.subprocess, 'run', side_effect=[response]) as run:
                self.assertIsNone(status.read_pr(17))
                run.assert_called_once()

    def fallback(self, bad_field=None, changed_head=False):
        def query(*args, attempts, unavailable=None):
            fields = args[-1]
            if fields == status.PR_FIELDS or bad_field in fields.split(','):
                return None
            part = dict.fromkeys(fields.split(','), [])
            part['headRefOid'] = 'fork-update' if changed_head and 'comments' in part else 'head'
            return part

        with patch.object(status, 'gh', side_effect=query):
            return status.read_pr(17)

    def test_split_queries_recover_the_details(self):
        details = self.fallback()
        self.assertEqual(set(details), set(status.PR_FIELDS.split(',')))
        self.assertEqual(details['headRefOid'], 'head')

    def test_failed_check_query_does_not_look_like_empty_checks(self):
        self.assertIsNone(self.fallback(bad_field='statusCheckRollup'))

    def test_different_heads_do_not_form_a_snapshot(self):
        self.assertIsNone(self.fallback(changed_head=True))


class Rivals(unittest.TestCase):
    def test_shared_problem_search_preserves_failed_and_empty_results(self):
        paths = ('statements/mo-1.lean', 'reductions/mo-1.R1.lean',
                 'proofs/mo-1.R1.H1.lean', 'proofs/mo-2.lean')

        def search(*args):
            return None if args[args.index('--search') + 1] == 'mo-1' else []

        with patch.object(status, 'gh', side_effect=search) as gh:
            results = status.rival_searches([dict(files=[dict(path=path)]) for path in paths])

        self.assertEqual(gh.call_count, 2)
        self.assertEqual(results, {'mo-1': None, 'mo-2': []})

    def test_parent_reduction_does_not_match_child(self):
        target = 'reductions/oeis-a252668.R1.H1.R1.lean'
        pr = dict(files=[dict(path=target)])
        parent = dict(number=140718, author=dict(login='other'), state='MERGED',
                      files=[dict(path='reductions/oeis-a252668.R1.lean')])
        batch = dict(parent, number=140719, files=[
            dict(path='proofs/oeis-a1.lean'), dict(path='proofs/oeis-a2.lean'), dict(path=target)])
        rivals = status.find_rivals(pr, [parent, batch], 'me')
        self.assertEqual([r['number'] for r in rivals], [140719])
        self.assertTrue(rivals[0]['same_file'])

    def test_companion_proof_matches_only_its_statement(self):
        pr = dict(files=[dict(path='statements/oeis-a1.lean')])
        companion = dict(number=10, author=dict(login='other'), state='OPEN',
                         files=[dict(path='proofs/oeis-a1.lean')])
        child = dict(companion, number=11, files=[dict(path='proofs/oeis-a1.R1.H1.lean')])
        rivals = status.find_rivals(pr, [companion, child], 'me')
        self.assertEqual([r['number'] for r in rivals], [10])
        self.assertTrue(rivals[0]['companion_proof'])
        self.assertFalse(rivals[0]['same_file'])


class HeadAge(unittest.TestCase):
    def test_merged_batch_requires_the_exact_file_on_main(self):
        path = 'proofs/mo-252660.lean'
        rival = dict(state='merged', same_file=True, overlapping_paths=[path])
        with patch.object(status, 'gh', return_value=None):
            self.assertIsNone(status.merged_rival([rival]))
        with patch.object(status, 'gh', return_value={'path': path, 'type': 'file'}):
            self.assertEqual(status.merged_rival([rival]), rival)

    def test_existing_branch_gets_a_full_hour_after_filing(self):
        pr = dict(createdAt='2026-12-02T13:55:00Z')
        with patch.object(status, 'last_push', return_value=NOON - dt.timedelta(hours=2)):
            self.assertEqual(status.head_age_minutes(pr, NOON), 5)

    def test_refresh_restarts_the_wait(self):
        pr = dict(createdAt='2026-12-02T11:00:00Z')
        with patch.object(status, 'last_push', return_value=NOON - dt.timedelta(minutes=10)):
            self.assertEqual(status.head_age_minutes(pr, NOON), 10)


class TimeBox(unittest.TestCase):
    def setUp(self):
        clock = patch.object(status.pace, 'read', return_value=[])
        clock.start()
        self.addCleanup(clock.stop)

    def actions(self, entry, at=NOON):
        return status.box_actions(plan(entry), at)

    def test_nothing_in_progress_and_the_template_are_not_entries(self):
        self.assertEqual(self.actions('Nothing.\n\n> **A…… — state.** Started: 2026-12-02 14:00 UTC.'), [])

    def test_a_quoted_entry_is_checked_like_any_other(self):
        self.assertTrue(self.actions('> '+BOX+'Half-time answer: no. Lean verifies one case.')[0].startswith('PARK NOW A1'))
        late = dt.datetime(2026, 12, 3, 4, 0, tzinfo=UTC)
        self.assertTrue(self.actions('> '+BOX+'Half-time answer: yes.', late)[0].startswith('TIME BOX OVER for A1'))

    def test_an_entry_without_times_is_listed(self):
        self.assertIn('Started:', self.actions('- **A1 — proving.** [Notes](x)')[0])

    def test_an_overrun_box_is_listed(self):
        late = dt.datetime(2026, 12, 3, 4, 0, tzinfo=UTC)
        self.assertTrue(self.actions(BOX+'Half-time answer: yes, one file.', late)[0].startswith('TIME BOX OVER for A1'))

    def test_the_half_time_answer_is_due_only_after_half_the_box(self):
        early = dt.datetime(2026, 12, 2, 6, 0, tzinfo=UTC)
        self.assertEqual(self.actions(BOX+'[Notes](x)', early), [])
        self.assertTrue(self.actions(BOX+'[Notes](x)')[0].startswith('HALF-TIME ANSWER due'))

    def test_a_placeholder_is_not_an_answer(self):
        for tail in ('Half-time answer: …. [Notes](x)', 'Half-time answer: [Notes](x)', 'Half-time answer: ...'):
            self.assertEqual(len(self.actions(BOX+tail)), 1, tail)
        self.assertEqual(self.actions(BOX+'Half-time answer: yes, two reduction steps that each fit.'), [])

    def test_an_answer_that_is_neither_yes_nor_no_is_not_an_answer(self):
        for tail in ('Half-time answer: the general Lean route is unverified. First settle one step.',
                     'Half-time answer: yesterday it looked possible.', 'Half-time answer: to be assessed'):
            self.assertTrue(self.actions(BOX+tail)[0].startswith('HALF-TIME ANSWER due'), tail)
        early = dt.datetime(2026, 12, 2, 6, 0, tzinfo=UTC)
        self.assertEqual(self.actions(BOX+'Half-time answer: the route is unverified.', early), [])

    def test_a_no_means_park_at_once(self):
        early = dt.datetime(2026, 12, 2, 6, 0, tzinfo=UTC)
        for at in (early, NOON):
            self.assertTrue(self.actions(BOX+'Half-time answer: No, the certificate does not fit.', at)[0]
                            .startswith('PARK NOW A1'))

    def test_two_entries_are_one_too_many(self):
        two = '- '+BOX+'Half-time answer: yes.\n- '+BOX.replace('A1', 'A2')+'Half-time answer: yes.'
        self.assertIn('2 problems in progress', self.actions(two)[0])


class Sections(unittest.TestCase):
    def test_a_section_stops_at_the_next_heading_of_either_level(self):
        text = plan('entry', '| [A5](problems/a5/README.md) | x | y |\n')
        self.assertEqual(status.section(text, 'In progress').strip(), 'entry')
        self.assertIn('problems/a5/', status.section(text, 'Parked'))
        self.assertNotIn('problems/a7/', status.section(text, 'Parked'))
        self.assertEqual(status.section(text, 'Missing'), '')


class Unboxed(unittest.TestCase):
    LOG = ('#c1 9000\nproblems/a5/Proof.lean\nproblems/a5/README.md\n#c2 3000\nproblems/a5/Proof.lean\n'
           'problems/a5/Other.lean\n#c3 3000\nproblems/a6/check.py\n#c4 3000\nproblems/a8/README.md\n#c5 3000\nPLAN.md\n')

    def test_commits_are_counted_once_each_and_readme_edits_are_not_work(self):
        self.assertEqual(status.tally(self.LOG), {'a5': (2, True, 100), 'a6': (1, False, 0)})

    def test_lean_work_without_a_time_box_is_listed_and_one_check_script_is_not(self):
        actions = status.unboxed_actions(plan(), status.tally(self.LOG))
        self.assertEqual(len(actions), 1)
        self.assertTrue(actions[0].startswith('NO TIME BOX on a5'))

    def test_several_commits_without_lean_are_listed(self):
        self.assertEqual(len(status.unboxed_actions(plan(), {'a6': (4, False, 90)})), 1)

    def test_a_problem_in_progress_or_parked_is_not_listed_here(self):
        boxed = BOX+'Half-time answer: yes. [Notes](problems/a5/README.md)'
        self.assertEqual(status.unboxed_actions(plan(boxed), {'a5': (9, True, 90)}), [])
        self.assertEqual(status.unboxed_actions(plan('> ' + boxed), {'a5': (9, True, 90)}), [])
        parked = plan(parked='| [A5](problems/a5/README.md) | x | y |\n')
        self.assertEqual(status.unboxed_actions(parked, {'a5': (9, True, 90)}), [])

    def test_the_template_line_does_not_count_as_an_entry(self):
        template = 'Nothing.\n\n> **A5 — state.** [Notes](problems/a5/README.md)'
        self.assertEqual(len(status.unboxed_actions(plan(template), {'a5': (2, True, 90)})), 1)


    def test_the_fast_lane_ends_after_thirty_minutes(self):
        self.assertEqual(status.unboxed_actions(plan(), {'a5': (6, True, 29)}), [])
        self.assertTrue(status.unboxed_actions(plan(), {'a5': (6, True, 30)}))

    def test_a_checked_proof_awaiting_filing_is_not_unboxed_work(self):
        text = plan()+'\n## Checked, not filed\n\n| `a5` | [notes](problems/a5/README.md) |\n'
        self.assertEqual(status.unboxed_actions(text, {'a5': (6, True, 90)}), [])

    def test_long_follow_up_on_a_filed_or_parked_problem_needs_a_box(self):
        text = plan()+'\n## Checked, not filed\n\n| `a5` | [notes](problems/a5/README.md) |\n'
        self.assertEqual(status.unboxed_actions(text, {'a5': (6, True, 119)}), [])
        [action] = status.unboxed_actions(text, {'a5': (12, True, 150)})
        self.assertIn('already filed, checked or parked', action)
        parked = plan(parked='| [A5](problems/a5/README.md) | x | y |\n')
        self.assertEqual(len(status.unboxed_actions(parked, {'a5': (12, True, 150)})), 1)

    def test_waiting_row_recognizes_the_filed_path_after_a_proof_is_moved(self):
        text = plan().replace('\nrows\n', (
            '\n| [MO 368169](proofs/mo-368169.lean) | [Receipt](https://lefttosolve.com/r/31639) |\n'
            '| [MO 123](proofs/mo-123.lean) | Compare [this proof](proofs/mo-456.lean). |\n'
            '| [MO 789 R1](reductions/mo-789.R1.lean) | queued |\n'
        ))
        work = {name: (5, True, 90) for name in ('mo-368169', 'mo-456', 'mo-789.R1', 'mo-789')}
        actions = status.unboxed_actions(text, work)
        self.assertEqual(len(actions), 2)
        self.assertTrue(actions[0].startswith('NO TIME BOX on mo-456:'))
        self.assertTrue(actions[1].startswith('NO TIME BOX on mo-789:'))


class Unfiled(unittest.TestCase):
    def test_every_row_with_a_local_proof_is_listed_for_filing(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        text = plan()+f'\n## Checked, not filed\n\n| Problem | Notes |\n| --- | --- |\n| `{proof}` | x |\n| `no-such-id` | x |\n'
        actions = status.unfiled_actions(text)
        self.assertEqual(len(actions), 1)
        self.assertTrue(actions[0].startswith(f'FILE NOW {proof}'))
        self.assertEqual(status.unfiled_actions(plan()), [])

    def test_linked_checked_proof_with_a_display_name_keeps_its_handoff(self):
        text = plan()+('\n## Checked, not filed\n\n'
                       '| MO 484262 | [Proof](proofs/mo-484262.lean) | '
                       'Next check via GitHub. Next check at 2026-12-02 14:01 UTC. |\n')
        with TemporaryDirectory() as directory, patch.object(status, 'ROOT', Path(directory)):
            proof = Path(directory) / 'proofs/mo-484262.lean'
            proof.parent.mkdir()
            proof.touch()
            [deferred] = status.unfiled_actions(text, at=NOON)
            self.assertTrue(deferred.startswith('FILING DEFERRED mo-484262'))
            [due] = status.unfiled_actions(text, at=NOON + dt.timedelta(minutes=1))
            self.assertTrue(due.startswith('CHECK FILING mo-484262'))

    def test_a_checked_reduction_uses_the_signed_site_queue(self):
        reduction = sorted(status.ROOT.glob('reductions/*.lean'))[0].stem
        text = plan()+f'\n## Checked, not filed\n\n| `{reduction}` | x |\n'
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            self.assertIn(f'scripts/site_submit.py reductions/{reduction}.lean', status.unfiled_actions(text)[0])
            retry = '2026-12-05T00:10:00+00:00'
            [deferred] = status.unfiled_actions(text, site_retry=retry)
            self.assertTrue(deferred.startswith(f'FILING DEFERRED {reduction}'))
            self.assertIn(retry, deferred)
            self.assertNotIn('scripts/site_submit.py', deferred)

    def test_dated_plan_handoff_schedules_a_check_even_during_post_cooldown(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        text = plan()+f'\n## Checked, not filed\n\n| `{proof}` | Next check at 2026-12-02 14:01 UTC. |\n'
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            [deferred] = status.unfiled_actions(text, at=NOON)
            self.assertTrue(deferred.startswith(f'FILING DEFERRED {proof}'))
            self.assertIn('14:01 UTC', deferred)
            self.assertNotIn('scripts/site_submit.py', deferred)
            self.assertEqual(status.separate_deferred([deferred]), ([], [deferred]))
            for cooldown in (None, '2026-12-02T14:10:00+00:00'):
                with self.subTest(cooldown=cooldown):
                    [due] = status.unfiled_actions(text, site_retry=cooldown,
                                                   at=NOON + dt.timedelta(minutes=1))
                    self.assertTrue(due.startswith(f'CHECK FILING {proof}'))
                    self.assertNotIn('scripts/site_submit.py', due)
                    self.assertEqual(status.separate_deferred([due]), ([due], []))

    def test_plan_check_keeps_seconds_until_the_deadline(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        text = plan()+f'\n## Checked, not filed\n\n| `{proof}` | Next check at 2026-12-02 14:01:41 UTC. |\n'
        deadline = NOON + dt.timedelta(minutes=1, seconds=41)
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            [deferred] = status.unfiled_actions(text, at=deadline - dt.timedelta(seconds=1))
            self.assertTrue(deferred.startswith(f'FILING DEFERRED {proof}'))
            self.assertIn('14:01:41 UTC', deferred)
            [due] = status.unfiled_actions(text, at=deadline)
            self.assertTrue(due.startswith(f'CHECK FILING {proof}'))

    def test_receipt_cooldown_delays_only_checks_that_require_receipts(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        row = f'| `{proof}` | Next check at 2026-12-02 14:01 UTC.'
        text = plan()+'\n## Checked, not filed\n\n'+row
        receipt_text = text + ' Next check via site receipts. |\n'
        cutoff = '2026-12-02T14:10:30+00:00'
        due_at = NOON + dt.timedelta(minutes=1)
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            [deferred] = status.unfiled_actions(receipt_text, at=due_at, receipt_retry=cutoff)
            self.assertTrue(deferred.startswith(f'FILING DEFERRED {proof}'))
            self.assertIn('14:10:30 UTC', deferred)
            [independent] = status.unfiled_actions(text+' |\n', at=due_at, receipt_retry=cutoff)
            self.assertTrue(independent.startswith(f'CHECK FILING {proof}'))
            [due] = status.unfiled_actions(receipt_text, at=dt.datetime.fromisoformat(cutoff),
                                           receipt_retry=cutoff)
            self.assertTrue(due.startswith(f'CHECK FILING {proof}'))

    def test_shared_github_cooldown_defers_exact_github_check_only(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        row = f'| `{proof}` | Next check at 2026-12-02 14:01 UTC.'
        text = plan() + '\n## Checked, not filed\n\n' + row
        due_at = NOON + dt.timedelta(minutes=1)
        cutoff = NOON + dt.timedelta(minutes=10, seconds=30)
        github = text + ' Next check via GitHub. |\n'
        receipts = text + ' Next check via site receipts. |\n'
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            [deferred] = status.unfiled_actions(github, at=due_at, github_retry=cutoff)
            self.assertTrue(deferred.startswith(f'FILING DEFERRED {proof}'))
            self.assertIn('14:10:30 UTC', deferred)
            [independent] = status.unfiled_actions(receipts, at=due_at, github_retry=cutoff)
            self.assertTrue(independent.startswith(f'CHECK FILING {proof}'))
            [due] = status.unfiled_actions(github, at=cutoff, github_retry=cutoff)
            self.assertTrue(due.startswith(f'CHECK FILING {proof}'))
            native_git = text + ' Next check via native Git. |\n'
            [native_due] = status.unfiled_actions(native_git, at=due_at, github_retry=cutoff)
            self.assertTrue(native_due.startswith(f'CHECK FILING {proof}'))
            self.assertIn('native Git check is due', native_due)

    @patch.object(status.pace, 'read', return_value=[])
    def test_pending_site_attempt_replaces_filing_prompt_for_its_path(self, _journal):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/'proofs').mkdir()
            (root/'proofs/sample.lean').touch()
            (root/'proofs/other.lean').touch()
            plan_path = root/'PLAN.md'
            plan_path.write_text('## Checked, not filed\n\n| `sample` | x |\n| `other` | x |\n')
            attempts = [('attempt', {'handle': 'solver', 'blobs': {'proofs/sample.lean': 'abc'}})]
            with patch.multiple(status, ROOT=root, PLAN=plan_path), patch.object(
                    status, 'pending_attempts', return_value=attempts), patch.object(
                    status, 'recent_work', return_value={}), patch.object(
                    status, 'site_reconciliation_cooldown', return_value=None):
                reconciliation, filing = status.plan_actions(NOON)
                plan_path.write_text('## Checked, not filed\n\n'
                                     '| `sample` | Next check at 2026-12-02 14:01 UTC. |\n'
                                     '| `other` | x |\n')
                immediate, deferred = status.separate_deferred(status.plan_actions(NOON))
                self.assertEqual(immediate, [filing])
                self.assertEqual(len(deferred), 1)
                self.assertIn('reconcile @solver receipt for proofs/sample.lean', deferred[0])
                self.assertIn('14:01:00 UTC', deferred[0])
                self.assertEqual(status.plan_actions(NOON + dt.timedelta(minutes=1)),
                                 [reconciliation, filing])
                with patch.object(status, 'site_reconciliation_cooldown',
                                  return_value='2026-12-02T14:02:30+00:00'):
                    immediate, deferred = status.separate_deferred(status.plan_actions(NOON))
                    self.assertEqual(immediate, [filing])
                    self.assertEqual(len(deferred), 1)
                    self.assertIn('14:02:30 UTC', deferred[0])
            self.assertIn('SITE attempt: verify @solver receipt for proofs/sample.lean', reconciliation)
            self.assertTrue(filing.startswith('FILE NOW other'))

    def test_only_post_check_network_wait_is_background_filing(self):
        self.assertFalse(status.background_filing({'phase': 'waiting_for_network'}))
        self.assertTrue(status.background_filing({
            'phase': 'waiting_for_network',
            'reason': 'checker accepted; waiting to refresh upstream before filing',
        }))
        self.assertFalse(status.background_filing({'phase': 'waiting_for_reduction'}))

    def test_checked_rows_with_a_live_network_wait_do_not_require_filing_again(self):
        proof = sorted(status.ROOT.glob('proofs/*.lean'))[0].stem
        text = plan()+f'\n## Checked, not filed\n\n| `{proof}` | x |\n'
        for phase in ('checking', 'waiting_for_network'):
            with self.subTest(phase=phase):
                info = {'phase': phase}
                with patch.object(status, 'read_watcher', return_value=(info, True)):
                    self.assertEqual(status.unfiled_actions(text), [])
                with patch.object(status, 'read_watcher', return_value=(info, False)):
                    self.assertTrue(status.unfiled_actions(text)[0].startswith(f'FILE NOW {proof}'))

    def test_waiting_row_observes_its_service_deadline(self):
        text = (
            '## Waiting on the platform\n'
            '| [Replacement](proofs/sample.lean) | Next check at 2026-12-02 14:01 UTC. Next check via GitHub. |\n'
            '| Receipt | Next check at 2026-12-02 14:01 UTC. Next check via site receipts. |\n'
            '| Unscheduled | Open |\n'
            'Staged submissions whose watchers file them at the merge.\n'
            '| Staged | Next check at 2026-12-02 14:01 UTC. |\n'
        )
        github_retry = NOON + dt.timedelta(minutes=5)
        receipt_retry = NOON + dt.timedelta(minutes=2)
        self.assertEqual(status.waiting_actions(
            text, receipt_retry, github_retry=github_retry, receipt_retry=receipt_retry.isoformat()), [
                'FILING DEFERRED WAITING Replacement: next check at 2026-12-02 14:05:00 UTC',
                'CHECK FILING Receipt: verify the scheduled outcome in filings.json',
            ])
        self.assertEqual(status.waiting_actions(text, github_retry, github_retry=github_retry), [
            'CHECK FILING Replacement: verify the scheduled outcome in filings.json',
            'CHECK FILING Receipt: verify the scheduled outcome in filings.json',
        ])

    def test_native_git_waiting_check_uses_only_its_scheduled_time(self):
        row = ('## Waiting on the platform\n'
               '| [Proof](proofs/sample.lean) | Next check at 2026-12-02 14:01 UTC. '
               'Next check via native Git. |\n')
        due_at = NOON + dt.timedelta(minutes=1)
        retry = NOON + dt.timedelta(minutes=10)
        [check] = status.waiting_checks(row, due_at, github_retry=retry)
        self.assertEqual(check['services'], ['native_git'])
        self.assertTrue(check['due'])
        self.assertEqual(status.waiting_actions(row, due_at, github_retry=retry), [
            'CHECK FILING Proof: verify the scheduled outcome in filings.json by native Git',
        ])
        [both] = status.waiting_checks(row.replace('native Git.', 'native Git. Next check via GitHub.'),
                                      due_at, github_retry=retry)
        self.assertFalse(both['due'])
        self.assertEqual(both['services'], ['github', 'native_git'])

    def test_waiting_check_records_keep_exact_paths_and_both_service_deadlines(self):
        text = (
            '## Waiting on the platform\n'
            '| [A1](proofs/a1.lean) | Next check at 2026-12-02 14:01 UTC. '
            'Next check via site receipts. Next check via GitHub. |\n'
            '| [A2](https://example.com/) | Next check at 2026-12-02 14:01 UTC. |\n'
            'Staged submissions whose watchers file them at the merge.\n'
            '| [A3](proofs/a3.lean) | Next check at 2026-12-02 14:01 UTC. |\n'
        )
        receipt = '2026-12-02T14:10:30+00:00'
        github = NOON + dt.timedelta(minutes=5)
        first, second = status.waiting_checks(
            text, github, receipt_retry=receipt, github_retry=github)
        self.assertEqual(first, dict(label='A1', path='proofs/a1.lean',
                                     services=['site_receipts', 'github'], due=False,
                                     scheduled_utc='2026-12-02T14:01:00+00:00',
                                     next_check_utc=receipt))
        self.assertEqual(second['path'], None)
        self.assertEqual(second['services'], ['github'])
        self.assertTrue(second['due'])

    def test_staged_file_with_a_missing_watcher_is_reported(self):
        text = ('## Waiting on the platform\n\nStaged submissions whose watchers file them at the merge.\n'
                '| Problem | Staged file | Waiting for |\n'
                '| A5 | [Accepted locally](proofs/oeis-a5.lean) | Statement |\n')
        with patch.object(status, 'read_watcher', return_value=({}, False)):
            self.assertIn('restore its filing watcher', status.staged_actions(text)[0])
        with patch.object(status, 'read_watcher', return_value=({'phase': 'waiting_for_statement'}, True)):
            self.assertEqual(status.staged_actions(text), [])

    def test_staged_uncertain_write_waits_for_latest_deadline_then_reconciles(self):
        text = ('## Waiting on the platform\n\nStaged submissions whose watchers file them at the merge.\n'
                '| A5 | [Accepted locally](proofs/oeis-a5.lean) | Next check at 2026-12-02 14:20 UTC |\n')
        info = dict(phase='submitting', branch='oma/a5', head='abc',
                    next_retry_utc=(NOON + dt.timedelta(minutes=10)).isoformat())
        github_retry = NOON + dt.timedelta(minutes=30)
        with patch.object(status, 'read_watcher', return_value=(info, False)):
            immediate, deferred = status.separate_deferred(
                status.staged_actions(text, at=NOON, github_retry=github_retry))
            self.assertEqual(immediate, [])
            self.assertIn('14:30:00 UTC', deferred[0])
            self.assertIn('oma/a5 at abc', deferred[0])
            self.assertIn('14:20:00 UTC', status.staged_actions(text, at=NOON)[0])
            self.assertEqual(status.staged_actions(text, at=github_retry, github_retry=github_retry), [
                'STAGED oeis-a5: reconcile the recorded fork branch with upstream before restarting (oma/a5 at abc)',
            ])

    def test_only_a_live_watcher_holding_the_lock_is_described_as_running(self):
        with TemporaryDirectory() as tmp, patch.object(status, 'ROOT', Path(tmp)):
            path = Path(tmp)/'proofs'/'sample.lean'
            path.parent.mkdir()
            path.touch()
            state = Path(tmp)/'.oma'/'watch'/'sample'
            state.mkdir(parents=True)
            (state/'status.json').write_text(json.dumps({
                'pid': os.getpid(), 'phase': 'submitting', 'reason': 'next attempt in 300 seconds',
            }))
            text = plan()+'\n## Checked, not filed\n\n| `sample` | x |\n'
            with (state/'lock').open('w') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                self.assertEqual(status.unfiled_actions(text), [])
                watcher, = status.watcher_statuses(NOON)
                self.assertEqual(watcher['id'], 'sample')
                self.assertTrue(watcher['running'])
                self.assertEqual(watcher['reason'], 'next attempt in 300 seconds')
            action, = status.unfiled_actions(text)
            self.assertTrue(action.startswith('CHECK FILING sample'))
            self.assertIn('Verify the fork branch and search for the PR', action)
            self.assertNotIn('--run', action)
            scheduled = text.replace('| x |', '| Next check at 2026-12-02 14:01 UTC |')
            deferred, = status.unfiled_actions(scheduled, at=NOON)
            self.assertTrue(deferred.startswith('FILING DEFERRED sample'))
            self.assertIn('14:01 UTC', deferred)
            due, = status.unfiled_actions(scheduled, at=NOON + dt.timedelta(minutes=1))
            self.assertEqual(due, action)
            (state/'status.json').write_text(json.dumps({
                'phase': 'submitting', 'next_retry_utc': '2026-12-02T14:02:30+00:00',
            }))
            deferred, = status.unfiled_actions(scheduled, at=NOON + dt.timedelta(minutes=1))
            self.assertTrue(deferred.startswith('FILING DEFERRED sample'))
            self.assertIn('14:02:30 UTC', deferred)
            due, = status.unfiled_actions(scheduled, at=NOON + dt.timedelta(minutes=2, seconds=30))
            self.assertEqual(due, action)


class SiteReceipts(unittest.TestCase):
    def enter(self, manager):  # TestCase.enterContext needs Python 3.11
        value = manager.__enter__()
        self.addCleanup(manager.__exit__, None, None, None)
        return value

    def setUp(self):
        directory = Path(self.enter(TemporaryDirectory()))
        self.enter(patch.multiple(status, SITE_RECEIPT_LOCK=directory / 'receipt.lock',
                                         SITE_RECEIPT_COOLDOWN=directory / 'receipt-retry'))

    def test_concurrent_lookup_defers_without_calling_curl(self):
        with status.SITE_RECEIPT_LOCK.open('a') as lock, patch.object(status.subprocess, 'run') as run:
            status.fcntl.flock(lock, status.fcntl.LOCK_EX | status.fcntl.LOCK_NB)
            diagnostics = {}
            self.assertIsNone(status.site_receipts(['proofs/sample.lean'], diagnostics))
            self.assertEqual(diagnostics, {'deferred': True, 'reason': 'receipt lookup already running'})
            run.assert_not_called()

    def test_reads_exact_paths_in_one_request(self):
        path = 'proofs/mo-271362.lean'
        missing = 'proofs/mo-474637.lean'
        receipt = {'seq': 20337, 'handle': 'solver'}
        payload = {'enabled': True, 'live': True, 'earliest': {path: receipt}}
        with patch.object(status.subprocess, 'run') as run:
            run.return_value = CompletedProcess([], 0, json.dumps(payload) + '\n200')
            self.assertEqual(status.site_receipts([path, missing]), dict(payload, paths=[path, missing]))
        self.assertIn(f'paths={path},{missing}', run.call_args.args[0])
        self.assertEqual(run.call_args.kwargs['timeout'], 13)

    def test_incomplete_response_is_unavailable(self):
        diagnostics = {}
        with patch.object(status.subprocess, 'run') as run:
            run.return_value = CompletedProcess([], 0, '{"enabled": true, "live": true}\n200')
            self.assertIsNone(status.site_receipts(['proofs/sample.lean'], diagnostics))
            self.assertEqual(diagnostics['error'], 'InvalidReceiptResponse')
            self.assertEqual(diagnostics['next_retry_utc'], status.site_receipt_cooldown())
            self.assertIsNone(status.site_receipts(['proofs/another.lean']))
            run.assert_called_once()

    def test_successful_response_preserves_receipt_and_honors_retry_headers(self):
        path = 'proofs/sample.lean'
        payload = {'enabled': True, 'live': True, 'earliest': {path: {'seq': 34, 'handle': 'solver'}}}

        def success(command, **kwargs):
            Path(command[command.index('--dump-header') + 1]).write_text(
                'HTTP/2 200\nRetry-After: 240\n\n')
            return CompletedProcess([], 0, json.dumps(payload) + '\n200')

        diagnostics = {}
        with patch.object(status.subprocess, 'run', side_effect=success) as run:
            self.assertEqual(status.site_receipts([path], diagnostics), dict(payload, paths=[path]))
            retry_at = dt.datetime.fromisoformat(diagnostics['next_retry_utc'])
            self.assertGreater(retry_at - dt.datetime.now(dt.timezone.utc), dt.timedelta(seconds=230))
            self.assertIsNone(status.site_receipts(['proofs/another.lean']))
            run.assert_called_once()

    def test_gateway_failure_preserves_diagnostics_and_does_not_retry(self):
        def gateway(command, **kwargs):
            Path(command[command.index('--dump-header') + 1]).write_text(
                'HTTP/2 502\nRetry-After: 120\nX-Request-ID: gateway-123\nSet-Cookie: private\n\n')
            return CompletedProcess([], 0, 'Bad Gateway\n502')

        diagnostics = {}
        with TemporaryDirectory() as directory:
            cooldown = Path(directory) / 'receipt-retry'
            with patch.object(status, 'SITE_RECEIPT_COOLDOWN', cooldown), \
                    patch.object(status.subprocess, 'run', side_effect=gateway) as run:
                self.assertIsNone(status.site_receipts(['proofs/sample.lean'], diagnostics))
                retry_at = diagnostics.pop('next_retry_utc')
                deferred = {}
                self.assertIsNone(status.site_receipts(['proofs/another.lean'], deferred))
                self.assertEqual(deferred, {'deferred': True, 'next_retry_utc': retry_at})
                run.assert_called_once()
                self.assertGreater(dt.datetime.fromisoformat(retry_at) - dt.datetime.now(dt.timezone.utc),
                                   dt.timedelta(seconds=110))
                os.utime(cooldown, (1, 1))
                self.assertIsNone(status.site_receipt_cooldown())
        self.assertEqual(diagnostics, {'http_status': '502', 'curl_exit': 0,
                                       'retry-after': '120', 'x-request-id': 'gateway-123'})


class Refreshes(unittest.TestCase):
    HEALTH = dict(frontier=135445, merge_rate=490.0)

    def allowed(self, **pr):
        return status.refresh_allowed(pr, self.HEALTH)

    def test_the_first_refresh_is_allowed_wherever_the_frontier_is(self):
        self.assertTrue(self.allowed(number=159225, refreshes=0, head_age_minutes=60))

    def test_a_refreshed_pull_request_far_from_the_frontier_waits(self):
        self.assertFalse(self.allowed(number=159225, refreshes=1, head_age_minutes=5000))

    def test_near_the_frontier_one_more_is_allowed_after_six_hours(self):
        self.assertTrue(self.allowed(number=140000, refreshes=1, head_age_minutes=400))
        self.assertFalse(self.allowed(number=140000, refreshes=1, head_age_minutes=100))

    def test_two_or_more_refreshes_wait_even_after_the_frontier_passes(self):
        for count in (2, 5, 7):
            self.assertFalse(self.allowed(number=130000, refreshes=count, head_age_minutes=5000))

    def test_without_a_count_wait_for_branch_history(self):
        self.assertFalse(self.allowed(number=159225, refreshes=None, rescan_requested=True))
        self.assertFalse(self.allowed(number=159225, refreshes=None, rescan_requested=False))

    def test_do_now_lists_a_push_only_when_a_refresh_is_allowed(self):
        pr = dict(number=159225, id='oeis-a1', kind='proof', next='In the queue', ci='no CI result',
                  head_age_minutes=120, refreshes=0)
        self.assertTrue(status.do_now([pr], self.HEALTH)[0].startswith('PUSH ONCE to #159225'))
        self.assertEqual(status.do_now([dict(pr, refreshes=2)], self.HEALTH), [])
        self.assertEqual(status.do_now([dict(pr, ci='success')], self.HEALTH), [])
        self.assertEqual(status.do_now([dict(pr, rivals_unreadable=True)], self.HEALTH), [])


class Frontier(unittest.TestCase):
    def test_the_priority_lane_and_old_stragglers_are_not_the_frontier(self):
        merged = [dict(number=n) for n in (90000, 135000, 135100, 135200, 135445, 168000, 168010)]
        self.assertEqual(status.frontier_of(merged)['number'], 135445)


    def test_straggler_run_cannot_replace_recent_frontier(self):
        old = NOON - status.dt.timedelta(minutes=45)
        with TemporaryDirectory() as directory, patch.object(
                status, 'HISTORY', Path(directory) / 'frontier.jsonl'):
            status.merge_rate(229270, old)
            before = status.HISTORY.read_text()
            merged = [dict(number=n, createdAt=old.isoformat(), mergedAt=NOON.isoformat())
                      for n in (161000, 162000, 163000, 173739, 229440, 229503)]
            with patch.object(status, 'gh', return_value=merged):
                result = status.collect_frontier(NOON)
            self.assertNotIn('frontier', result)
            self.assertIn('#229503', result['frontier_warning'])
            self.assertEqual(status.HISTORY.read_text(), before)
            status.merge_rate(173739, NOON)
            self.assertEqual(status.frontier_history(), [(old, 229270)])

    def test_an_old_update_is_not_a_recent_merge(self):
        old = (NOON - status.dt.timedelta(hours=2)).isoformat()
        with patch.object(status, 'gh', side_effect=[
                [], [dict(number=170000, createdAt=old, mergedAt=old)]]):
            self.assertEqual(status.collect_frontier(NOON), dict(reachable=True))


if __name__ == '__main__':
    unittest.main()
