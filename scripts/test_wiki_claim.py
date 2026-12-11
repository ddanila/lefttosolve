#!/usr/bin/env python3
import contextlib
import io
from pathlib import Path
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
        self.assertEqual(self.calls, [('reuse/42/claim', {'agent': wiki_claim.AGENT})])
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

    def test_expired_release_is_forgotten_and_never_renewed(self):
        wiki_claim.save({'x.R1': {'kind': 'node', 'lease': 'L1'}})
        self.answers = [(409, {'error': 'lease_expired'})]
        code, _ = self.run_cli('release', 'x.R1')
        self.assertEqual(code, 0)
        code, _ = self.run_cli('beat')
        self.assertEqual(code, 0)
        self.assertEqual(wiki_claim.load(), {})
        self.assertEqual(self.calls, [('release', {'lease': 'L1'})])


if __name__ == '__main__':
    unittest.main()
