"""No-network tests of the automatic submission's target guard."""
import unittest
import tempfile
import json
from types import SimpleNamespace
from pathlib import Path
from unittest.mock import patch
import watch_a338942_submission as watcher
from watch_a338942_submission import candidate_state, sha, submission_urls, STATEMENT, merger_rejection, select_variant, own_proof_prs, PROOF


class TargetGuard(unittest.TestCase):
    def test_missing_statement_waits(self):
        self.assertEqual(candidate_state(None,False,sha(b'expected')), 'waiting_for_statement')

    def test_changed_statement_stops(self):
        self.assertEqual(candidate_state(b'changed',False,sha(b'expected')), 'statement_changed')

    def test_existing_proof_stops_even_with_matching_statement(self):
        self.assertEqual(candidate_state(b'expected',True,sha(b'expected')), 'already_proved')

    def test_existing_proof_stops_even_without_statement(self):
        self.assertEqual(candidate_state(None,True,sha(b'expected')), 'already_proved')

    def test_only_exact_target_without_proof_is_ready(self):
        self.assertEqual(candidate_state(b'expected',False,sha(b'expected')), 'ready')


class SubmissionURLs(unittest.TestCase):
    def test_canonical_url(self):
        self.assertEqual(submission_urls('https://github.com/lefttosolve2/open-math-agents/pull/123'),
                         ['https://github.com/lefttosolve2/open-math-agents/pull/123'])

    def test_pinned_client_legacy_url_is_normalized(self):
        self.assertEqual(submission_urls('https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/123'),
                         ['https://github.com/lefttosolve2/open-math-agents/pull/123'])

    def test_other_repository_is_rejected(self):
        self.assertEqual(submission_urls('https://github.com/other/open-math-agents/pull/123'), [])


class MergerVerdict(unittest.TestCase):
    def test_rejection_stops_even_when_ci_is_green(self):
        info = dict(mergedAt=None, comments=[dict(author={'login':'github-actions'}, body='Not merged: already on main')])
        self.assertIsNotNone(merger_rejection(info))
        self.assertIsNone(merger_rejection({**info, 'mergedAt':'2026-11-28'}))
        info['comments'][0]['author']['login'] = 'someone'
        self.assertIsNone(merger_rejection(info))

    def test_current_merger_account_rejection(self):
        info = dict(mergedAt=None, comments=[dict(author={'login':'lefttosolve-merger'}, body='Not merged: not shorter')])
        self.assertIsNotNone(merger_rejection(info))
        self.assertIsNone(merger_rejection({**info, 'mergedAt':'2026-11-28'}))


class AlternativeTargets(unittest.TestCase):
    def setUp(self):
        self.variants = [dict(name='ours', statement_sha256=sha(b'ours')),
                         dict(name='rival', statement_sha256=sha(b'rival'))]

    def test_selects_each_exact_target(self):
        for value in (b'ours', b'rival'):
            phase, variant = select_variant(value, False, self.variants)
            self.assertEqual(phase, 'ready')
            self.assertEqual(variant['name'], value.decode())

    def test_unknown_and_duplicate_targets_stop(self):
        self.assertEqual(select_variant(b'unknown', False, self.variants), ('statement_changed', None))
        self.assertEqual(select_variant(b'ours', False, self.variants*2), ('statement_changed', None))

    def test_existing_proof_takes_precedence(self):
        self.assertEqual(select_variant(b'rival', True, self.variants), ('already_proved', None))
        self.assertEqual(select_variant(None, False, self.variants), ('waiting_for_statement', None))

    def test_own_statement_does_not_block_proof(self):
        statement = dict(files=[dict(path=STATEMENT)])
        proof = dict(files=[dict(path=PROOF)])
        self.assertEqual(own_proof_prs([statement]), [])
        self.assertEqual(own_proof_prs([statement,proof]), [proof])



class CheckWorkspace(unittest.TestCase):
    def test_copies_exact_target_and_unmodified_tools(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            platform = base/'platform'
            state = base/'state'
            state.mkdir()
            for directory in ('tools','data','statements','proofs'):
                (platform/directory).mkdir(parents=True,exist_ok=True)
            (platform/'tools/check.sh').write_bytes(b'official checker')
            (platform/'data/catalog.json').write_bytes(b'catalog')
            (platform/STATEMENT).write_bytes(b'statement')
            (platform/PROOF).write_bytes(b'proof')
            (platform/'statements/unrelated.lean').write_bytes(b'unrelated')
            variant = dict(statement_sha256=sha(b'statement'),proof_sha256=sha(b'proof'))
            with patch.object(watcher,'PLATFORM',platform), patch.object(watcher,'STATE',state):
                dest = watcher.prepare_check_workspace(variant)
                self.assertEqual((dest/STATEMENT).read_bytes(), b'statement')
                self.assertEqual((dest/PROOF).read_bytes(), b'proof')
                self.assertEqual((dest/'tools/check.sh').read_bytes(), b'official checker')
                self.assertFalse((dest/'statements/unrelated.lean').exists())
                (platform/STATEMENT).write_bytes(b'changed')
                with self.assertRaises(AssertionError):
                    watcher.prepare_check_workspace(variant)

class UpdatedChecker(unittest.TestCase):
    def exercise(self, code, verdict, stale=False):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            platform, state = base/'platform', base/'state'
            state.mkdir()
            for directory in ('tools','data','statements','proofs'):
                (platform/directory).mkdir(parents=True,exist_ok=True)
            (platform/'tools/check.sh').write_bytes(b'new official tool')
            (platform/STATEMENT).write_bytes(b'statement')
            (platform/PROOF).write_bytes(b'proof')
            variant = dict(name='ours',statement_sha256=sha(b'statement'),proof_sha256=sha(b'proof'))
            context = dict(tools_sha256={'check.sh':sha(b'old official tool')})
            report = state/'merged-proof-check.json'
            if stale:
                report.write_text(json.dumps({'verdict':'accepted'}))
            def check(args, cwd, **kwargs):
                self.assertEqual((cwd/'tools/check.sh').read_bytes(),b'new official tool')
                self.assertFalse(report.exists(), 'Old verdict must be removed before checking')
                if verdict is not None:
                    report.write_text(json.dumps({'verdict':verdict,'reason':'test result'}))
                return SimpleNamespace(returncode=code,stdout='checked',stderr='')
            with patch.object(watcher,'PLATFORM',platform), patch.object(watcher,'STATE',state), patch.object(watcher,'run',side_effect=check) as run:
                if code == 0 and verdict == 'accepted':
                    watcher.check_current_tools(context,variant)
                else:
                    with self.assertRaises(AssertionError):
                        watcher.check_current_tools(context,variant)
                run.assert_called_once()
            record = json.loads((state/'checker-runs.jsonl').read_text())
            self.assertIn('check.sh',record['changes_from_preflight'])
            self.assertEqual(record['tools_sha256']['check.sh'],sha(b'new official tool'))
            self.assertEqual('error' in record, not (code == 0 and verdict == 'accepted'))

    def test_changed_tools_pass_and_continue(self):
        self.exercise(0,'accepted')

    def test_changed_tools_rejection_stops(self):
        self.exercise(0,'rejected')

    def test_nonzero_exit_cannot_authorize_submission(self):
        self.exercise(1,'accepted')

    def test_missing_verdict_cannot_reuse_previous_success(self):
        self.exercise(0,None,stale=True)

if __name__ == '__main__':
    unittest.main()
