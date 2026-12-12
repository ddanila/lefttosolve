"""No-network tests of the refresh decision."""
import unittest
from unittest.mock import patch

import refresh_stuck


class Decide(unittest.TestCase):
    def decide(self, state='open', runs=0, main=None, ours='a', refreshes=0, age=10**6):
        return refresh_stuck.decide(state, runs, main, ours, refreshes, age)

    def test_an_open_pull_request_without_a_check_is_refreshed_once(self):
        self.assertEqual(self.decide(), ('REFRESHED', True))

    def test_nothing_is_pushed_in_every_other_case(self):
        for arguments in (dict(state='merged'), dict(state='closed'), dict(runs=1), dict(main='a'), dict(main='b'),
                          dict(refreshes=1, age=30), dict(refreshes=2)):
            self.assertFalse(self.decide(**arguments)[1], arguments)

    def test_first_waits_an_hour_and_second_requires_six_hours_near_frontier(self):
        self.assertFalse(self.decide(age=59)[1])
        self.assertTrue(self.decide(age=60)[1])
        self.assertFalse(self.decide(refreshes=1, age=61)[1])
        self.assertFalse(self.decide(refreshes=1, age=361)[1])
        self.assertTrue(refresh_stuck.decide('open', 0, None, 'a', 1, 360, 20,
                                             {'frontier': 19, 'merge_rate': 1})[1])
        self.assertIn('tell Danila', self.decide(refreshes=2)[0])

    def test_a_rival_on_main_is_named(self):
        self.assertIn('SOMEONE ELSE', self.decide(main='b')[0])
        self.assertIn('our file', self.decide(main='a')[0])


class StartupFailures(unittest.TestCase):
    def setUp(self):
        self.run = {'head_sha': 'head', 'id': 42, 'status': 'completed', 'conclusion': 'startup_failure'}

    def test_only_confirmed_empty_startup_failures_allow_refresh(self):
        data = {'total_count': 1, 'workflow_runs': [self.run]}
        with patch.object(refresh_stuck.singles, 'api', return_value=({'total_count': 0}, '')) as api:
            self.assertEqual(refresh_stuck.started_runs(data, 'head'), (0, ''))
        self.assertIn('/runs/42/jobs', api.call_args.args[0])

    def test_unavailable_jobs_keep_the_refresh_pending(self):
        data = {'total_count': 1, 'workflow_runs': [self.run]}
        with patch.object(refresh_stuck.singles, 'api', return_value=(None, 'HTTP 502')):
            self.assertEqual(refresh_stuck.started_runs(data, 'head'), (None, 'HTTP 502'))

    def test_incomplete_or_mixed_runs_do_not_allow_refresh(self):
        with patch.object(refresh_stuck.singles, 'api') as api:
            for runs in ([self.run], [self.run, dict(self.run, conclusion='success')]):
                self.assertEqual(refresh_stuck.started_runs(
                    {'total_count': 2, 'workflow_runs': runs}, 'head'), (2, ''))
        api.assert_not_called()


class Refresh(unittest.TestCase):
    no_checks = ({'total_count': 0, 'check_runs': []}, '')

    def test_refresh_requires_confirmed_absence_of_commit_checks(self):
        for result in ((None, 'HTTP 502'), ({}, ''), ({'total_count': 0}, ''),
                       ({'total_count': False, 'check_runs': []}, ''),
                       ({'total_count': 1, 'check_runs': []}, ''),
                       ({'total_count': 0, 'check_runs': [{'id': 42}]}, ''),
                       ({'total_count': 1, 'check_runs': [{'id': 42}]}, '')):
            with patch.object(refresh_stuck.singles, 'api', side_effect=[
                ({'object': {'sha': 'old'}}, ''), result,
            ]) as api:
                diagnostic, moved = refresh_stuck.refresh('me/repo', 'work', 'old', 'tree')
                self.assertFalse(moved)
                self.assertIn('deferred', diagnostic)
                self.assertEqual(api.call_count, 2)
                self.assertIn('/commits/old/check-runs?', api.call_args.args[0])

    def test_gateway_after_update_reconciles_without_replaying(self):
        before = ({'object': {'sha': 'old'}}, '')
        after = ({'object': {'sha': 'new'}}, '')
        with patch.object(refresh_stuck.singles, 'api', side_effect=[
            before, self.no_checks, ({'sha': 'new'}, ''), (None, 'HTTP 502'), after,
        ]) as api:
            self.assertEqual(refresh_stuck.refresh('me/repo', 'work', 'old', 'tree'),
                             ('REFRESHED', True))
        self.assertEqual([call.args[2] for call in api.call_args_list if len(call.args) > 2],
                         ['POST', 'PATCH'])

    def test_unavailable_ref_after_update_defers_without_replaying(self):
        with patch.object(refresh_stuck.singles, 'api', side_effect=[
            ({'object': {'sha': 'old'}}, ''), self.no_checks, ({'sha': 'new'}, ''),
            (None, 'HTTP 502'), (None, 'GitHub cooldown'),
        ]) as api:
            diagnostic, moved = refresh_stuck.refresh('me/repo', 'work', 'old', 'tree')
        self.assertFalse(moved)
        self.assertIn('HTTP 502', diagnostic)
        self.assertIn('GitHub cooldown', diagnostic)
        self.assertIn('branch update to new unverified', diagnostic)
        self.assertIn('last observed head unavailable', diagnostic)
        self.assertEqual(api.call_count, 5)

    def test_fork_ahead_of_pr_defers_without_writing(self):
        with patch.object(refresh_stuck.singles, 'api',
                          return_value=({'object': {'sha': 'new'}}, '')) as api:
            diagnostic, moved = refresh_stuck.refresh('me/repo', 'work', 'old', 'tree')
        self.assertFalse(moved)
        self.assertIn('waiting for PR head', diagnostic)
        api.assert_called_once_with('repos/me/repo/git/ref/heads/work', attempts=1)


if __name__ == '__main__':
    unittest.main()
