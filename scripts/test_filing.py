"""Offline regression tests for the handoff from receipts to PRs."""
import datetime as dt
import unittest
from unittest.mock import patch

import filing
import on_main
import send_batch
import send_singles
import status

PATH = 'proofs/mo-478719.R2.H1.lean'
ROOT_PROOF = 'proofs/mo-478719.lean'
PARENT = 'reductions/mo-478719.R2.lean'
DATA = b'checked bytes'
NOW = dt.datetime(2026, 12, 12, 5, tzinfo=dt.timezone.utc)


def plan(cell):
    return ('## Waiting on the platform\n'
            f'| [MO 478719]({PATH}) | [Site receipt 84604](https://lefttosolve.com/r/84604) | '
            f'`{on_main.blob_id(DATA)[:10]}` | 0 | {cell} | Next check at 2026-12-12 06:58 UTC. |\n')


class Filing(unittest.TestCase):
    def test_confirmed_site_delivery_still_gets_receipt_checks(self):
        text = plan('site').replace('UTC. |', 'UTC. Next check via site receipts. |')
        self.assertEqual(status.receipt_actions(text, set(), NOW), [])
        due = NOW + dt.timedelta(hours=2)
        check, = status.waiting_checks(text, due)
        self.assertEqual(check['services'], ['site_receipts'])
        self.assertTrue(check['due'])
        self.assertIn('CHECK FILING', status.waiting_actions(text, due)[0])
        self.assertEqual(on_main.waiting_paths('\n' + text), {PATH: 'receipt 84604'})
        text = text.replace('Next check at 2026-12-12 06:58 UTC.', '')
        action, = status.receipt_actions(text, set(), NOW)
        self.assertIn('receipt #84604', action)
        self.assertNotIn('PR', action)

    def test_site_delivery_blocks_both_pr_senders(self):
        rows = filing.rows(plan('site'))
        single, single_held = send_singles.choose(rows, {PARENT}, set(), set(), lambda _: DATA)
        batch, batch_held = send_batch.screen_local(rows, set(), lambda _: DATA)
        self.assertFalse(single or batch)
        for held in (single_held, batch_held):
            self.assertIn((PATH, filing.blocker('site')), held)

    def test_receipt_poll_cannot_hide_missing_pr(self):
        for cell, label in [('Exact PR and receipt searches clear, desk showed zero other agents', 'REVIEW RIVALS'),
                            ('clear', 'CHECK PR'), ('None recorded', 'CHECK PR')]:
            action, = status.receipt_actions(plan(cell), set(), NOW)
            self.assertTrue(action.startswith(label))
            self.assertIn(PATH, action)
            self.assertIn('84604', action)
        for cell in ('covered', 'rival', 'unknown'):
            self.assertEqual(status.receipt_actions(plan(cell), set(), NOW), [])
        self.assertEqual(status.receipt_actions(plan('clear'), {PATH}, NOW), [])
        linked = plan('clear').replace('84604) |', '84604), [#1](https://github.com/x/y/pull/1) |')
        self.assertEqual(status.receipt_actions(linked, set(), NOW), [])
        action, = status.receipt_actions(plan('clear'), set(), NOW,
                                         receipt_retry='2026-12-12T05:10:00+00:00')
        self.assertTrue(action.startswith('FILING DEFERRED'))

    def test_senders_agree_and_never_treat_prose_as_authorization(self):
        for cell in ['clear', 'None recorded', 'None', 'None before, now #1', 'clear except #7',
                     'Exact PR and receipt searches clear', '', 'rival', 'unknown', 'covered']:
            rows = filing.rows(plan(cell))
            single, _ = send_singles.choose(rows, {PARENT}, set(), set(), lambda _: DATA)
            batch, _ = send_batch.screen_local(rows, set(), lambda _: DATA)
            self.assertEqual(set(single), set(batch))
            self.assertEqual(bool(batch), cell in ('clear', 'None recorded', 'None'))

    def test_explicit_send_reports_missing_or_unreviewed_paths(self):
        for rows in [[], filing.rows(plan('Exact PR and receipt searches clear'))]:
            with (patch('sys.argv', ['send_singles.py', '--git-head', '--send', PATH]),
                  patch.object(send_singles, 'queue_cooldown', return_value=None),
                  patch.object(send_singles, 'rows', return_value=rows),
                  patch.object(send_singles, 'api', return_value=({'login': 'owner'}, '')),
                  patch.object(on_main, 'native_main_tree', return_value=('a' * 40, 'tree', {PARENT: 'p'})),
                  patch.object(on_main, 'our_pull_requests', return_value=({}, {})),
                  patch.object(send_singles.Path, 'read_bytes', return_value=DATA),
                  patch.object(send_singles, 'file_one') as write):
                self.assertEqual(send_singles.main(), 1)
                write.assert_not_called()

    def test_pinned_ancestor_prevents_obsolete_step_or_reduction(self):
        for path in [PATH, 'reductions/mo-478719.R2.H1.R1.lean']:
            rows = filing.rows(plan('clear').replace(PATH, path))
            self.assertIn(ROOT_PROOF, send_singles.selected_paths(rows))
            tree = {PARENT, ROOT_PROOF}
            take, left = send_singles.choose(rows, tree, set(), set(), lambda _: DATA)
            self.assertFalse(take)
            self.assertIn('covered', left[0][1])
            self.assertFalse(send_batch.choose_upstream({path: DATA}, tree)[0])
            self.assertFalse(send_batch.choose_upstream({path: DATA}, {PARENT}, {ROOT_PROOF})[0])
