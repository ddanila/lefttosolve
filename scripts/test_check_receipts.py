"""Offline tests for the read-only receipt and proof credit check."""
import hashlib
import io
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import check_receipts as check
import site_submit as site

ID = 'a' * 24
COMMIT = 'b' * 40
PARENT = 'c' * 40
PATH = 'proofs/x.R1.H2.lean'
REDUCTION = 'reductions/x.R1.lean'
CONTENT = b'-- fixture\n'


class CreditTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        files = {PATH: CONTENT, REDUCTION: b'-- parent\n'}
        records = []
        for n, (path, body) in enumerate(files.items(), 1):
            (root / path).parent.mkdir()
            (root / path).write_bytes(body)
            records.append({'path': path, 'gitBlob': site.blob_sha(body), 'sha256': hashlib.sha256(body).hexdigest(),
                            'seq': n, 'handle': 'owner', 'submission': ID, 'state': 'queued'})
        self.proof, self.reduction = records
        self.submission = {'id': ID, 'state': 'live', 'handle': 'owner', 'receipts': records, 'accepted': 2,
                           'files': 2, 'rejected': [], 'manifest': site.build(files, 'owner', 'a', 'm')[0]}
        self.problem = {'id': 'x.R1.H2', 'solution': None, 'solved': False, 'reduction': 'x.R1',
                        'reduction_pr': site.SITE + '/r/2#' + REDUCTION}
        self.lookup = {'seq': 1, 'handle': 'owner', 'path': PATH, 'submission': '/api/submissions/' + ID}
        self.reads = {site.SITE + '/r/1': self.lookup, site.SITE + '/r/2': self.reduction,
                      site.SITE + '/api/submissions/' + ID: self.submission,
                      site.SITE + '/api/problems/x.R1.H2': self.problem}
        self.gh = []
        for mock in (patch.object(site, 'ROOT', root),
                     patch.object(site, 'reconciliation_json', side_effect=lambda url, *a, **kw: self.reads[url]),
                     patch.object(check.on_main, 'gh_json', side_effect=lambda *a, **kw: self.gh.pop(0))):
            mock.start()
            self.addCleanup(mock.stop)

    def report(self, *refs, code=0, bulk=False, **options):
        output = io.StringIO()
        with redirect_stdout(output):
            result = check.check(refs or ['1'], 'owner', bulk=bulk, **options)
        self.assertEqual(result, code, output.getvalue())
        return output.getvalue()

    def github(self, **fields):
        self.gh.append({'data': {'repository': fields}})

    def landed(self, blob=None):
        self.proof.update(state='landed', landed=COMMIT)
        self.reduction.update(state='landed', landed=PARENT)
        self.github(ref={'target': {'oid': COMMIT}})
        self.github(p0={'__typename': 'Blob', 'oid': blob or self.proof['gitBlob']},
                    p1={'__typename': 'Blob', 'oid': self.reduction['gitBlob']})

    def history(self, prior=None, landed='2026-12-27T22:43:16Z'):
        self.github(proof={'committedDate': landed},
                    commit={'committedDate': '2026-12-27T23:15:05+02:00', 'parents': {'totalCount': 1}},
                    added={'__typename': 'Blob'}, prior=prior)

    def solved(self, points=7):
        self.problem['solution'] = {'handle': 'owner', 'problem_id': 'x.R1.H2', 'points': points,
                                    'pr_url': site.SITE + '/r/1#' + PATH}

    def test_receipt_selects_whole_batch_once_without_github_for_queued_files(self):
        self.reduction['state'] = 'claimed'
        output = self.report('1', '2', '1', ID)
        self.assertIn('Receipts matched 2  Pending 2  Verified on main 0', output)
        self.assertEqual(site.reconciliation_json.call_count, 2)

    def test_account_priority_uses_the_sites_counted_decisions_once(self):
        self.submission['waste'] = dict(windowDays=7, decided=130, wasted=0, deprioritized=False)
        self.proof.update(state='rejected', reason='already on main')
        output = self.report('1', '2', ID, code=1)
        self.assertIn('Account queue penalty none  7-day window  0 Lean or lint errors in 130 counted decisions', output)
        self.assertEqual(output.count('Account queue penalty'), 1)
        self.assertIn('REJECTED  already on main', output)
        self.assertEqual(site.reconciliation_json.call_count, 2)

    def test_active_penalty_can_have_zero_decisions_in_the_new_window(self):
        self.submission['waste'] = dict(windowDays=7, decided=0, wasted=0, deprioritized=True,
                                        until='2026-12-29T04:00:00+02:00')
        output = self.report(ID, bulk=True)
        self.assertIn('Account queue penalty active until 2026-12-29 02:00:00 UTC', output)
        self.assertIn('Receipts matched 2  Pending 2', output)
        self.submission['waste']['until'] = 'bad timestamp'
        self.assertIn('penalty active  7-day window', self.report(ID))

    def test_unavailable_priority_does_not_change_receipt_results(self):
        valid = dict(windowDays=7, decided=2, wasted=1, deprioritized=False)
        for info in (None, 'bad', {}, dict(valid, windowDays=0), dict(valid, decided=True),
                     dict(valid, wasted=-1), dict(valid, wasted=3), dict(valid, deprioritized=0)):
            with self.subTest(info=info), patch.dict(self.submission, waste=info):
                output = self.report(ID)
                self.assertIn('Account queue penalty data unavailable', output)
                self.assertIn('Receipts matched 2  Pending 2', output)

    def test_wrong_account_does_not_supply_priority(self):
        self.submission.update(handle='other', waste=dict(windowDays=7, decided=99, wasted=0, deprioritized=False))
        self.assertNotIn('Account queue penalty', self.report(ID, code=1))

    def test_credited_even_if_step_flag_is_stale(self):
        self.landed()
        self.solved()
        report = self.report(ID)
        self.assertIn('Verified on main 2  Exact proof records 1  Recorded proof points 7', report)

    def test_zero_is_a_record(self):
        self.landed()
        self.solved(0)
        self.assertIn('on main  0 points', self.report())

    def bulk_rows(self):
        self.landed()
        self.solved(3)
        closure = dict(self.problem['solution'], problem_id='x', agent='reduction', polarity='proof',
                       pr_url=site.SITE + '/r/2#' + REDUCTION, points=1)
        rows = [self.problem['solution'], closure]
        self.reads[site.SITE + '/api/solved'] = {'count': 2, 'solved': rows}
        return rows

    def test_bulk_matches_credits_separately_and_skips_problem_lookups(self):
        self.bulk_rows()
        report = self.report(ID, bulk=True)
        self.assertIn('Exact proof records 1  Recorded proof points 3', report)
        self.assertIn('Exact closure records 1  Recorded closure points 1', report)
        self.assertEqual(site.reconciliation_json.call_count, 2)

    def test_bulk_never_counts_a_different_winner_or_wrong_path(self):
        proof, closure = self.bulk_rows()
        proof['pr_url'] = site.SITE + '/r/1#' + REDUCTION
        closure['handle'] = 'another'
        report = self.report(ID, code=1, bulk=True)
        self.assertEqual(report.count('REVIEW'), 2)
        self.assertIn('Exact proof records 0', report)
        self.assertIn('Exact closure records 0', report)

    def test_bulk_closure_needs_the_target_and_a_reduction_proof(self):
        for field, value in [('agent', 'test'), ('polarity', 'disproof')]:
            with self.subTest(field=field):
                self.bulk_rows()[1][field] = value
                self.assertIn('Exact closure records 0', self.report(ID, code=1, bulk=True))
        self.bulk_rows()[1]['problem_id'] = 'x.R1'
        self.reads[site.SITE + '/api/solved']['asOf'] = '2026-12-28T04:02:00Z'
        report = self.report(ID, bulk=True)
        self.assertIn('as of 2026-12-28T04:02:00Z', report)
        self.assertIn('(closure)  no entry in public list', report)

    def test_bulk_unavailable_partial_or_ambiguous_snapshot_is_not_a_negative(self):
        for rows in (None, {}, {'count': 2, 'solved': [{'problem_id': 'a'}]},
                     {'count': 2, 'solved': [{'problem_id': 'a'}] * 2}, {'count': 1, 'solved': [None]}):
            with self.subTest(rows=rows):
                self.landed()
                self.reads[site.SITE + '/api/solved'] = rows
                report = self.report(ID, code=1, bulk=True)
                self.assertEqual(report.count('credit unavailable'), 2)
                self.assertNotIn('no entry', report)
                self.assertNotIn('Recorded proof points', report)

    def test_queued_reason_needs_no_solutions_list(self):
        self.proof['reason'] = 'second try'
        report = self.report(ID, bulk=True)
        self.assertIn('queued  second try', report)
        self.assertNotIn('unknown', report)
        self.assertEqual(site.reconciliation_json.call_count, 1)

    def test_default_hold_from_receipt_converts_to_utc(self):
        self.landed()
        self.history()
        output = self.report()
        self.assertIn('no solution record yet', output)
        self.assertIn('2026-12-29 21:15:05 UTC', output)
        self.assertEqual(site.reconciliation_json.call_count, 3)

    def test_exact_parent_in_submission_before_registration(self):
        fallback = f'https://github.com/{check.on_main.UPSTREAM}/blob/main/{REDUCTION}'
        for link in (None, fallback):
            with self.subTest(link=link):
                self.problem.update(reduction_pr=link, created_at='')
                self.landed()
                self.history()
                self.assertIn('2026-12-29 21:15:05 UTC', self.report())

    def test_no_parent_hold_if_proof_landed_outside_window(self):
        for landed in ('2026-12-27T21:15:04Z', '2026-12-29T21:15:06Z'):
            with self.subTest(landed=landed):
                self.landed()
                self.history(landed=landed)
                self.assertNotIn('parent + 48 h', self.report())

    def test_external_parent_receipt_must_match_path(self):
        self.problem['reduction_pr'] = site.SITE + '/r/8'
        self.reads[site.SITE + '/r/8'] = {'seq': 8, 'path': 'reductions/other.lean', 'state': 'landed', 'landed': PARENT}
        self.landed()
        self.assertNotIn('parent + 48 h', self.report())

    def test_pull_request_parent_must_be_an_addition(self):
        self.problem['reduction_pr'] = f'https://github.com/{check.on_main.UPSTREAM}/pull/3'
        for prior in (None, {'oid': COMMIT}):
            with self.subTest(prior=prior):
                self.landed()
                self.github(pr={'merged': True, 'mergeCommit': {'oid': PARENT}})
                self.history(prior)
                self.assertEqual('parent + 48 h' in self.report(), prior is None)

    def test_unregistered_parent_has_no_predicted_date(self):
        self.landed()
        self.problem['reduction_pr'] = 'https://example.org/pull/42'
        self.assertNotIn('parent + 48 h', self.report())

    def test_no_credit_for_different_record(self):
        for update in ({'handle': 'other'}, {'problem_id': 'other'}, {'points': True},
                       {'pr_url': site.SITE + '/r/1#proofs/y.lean'}, {'pr_url': site.SITE + '/r/123'}):
            with self.subTest(update=update):
                self.landed()
                self.solved()
                self.problem['solution'].update(update)
                self.assertIn('Recorded proof points 0', self.report(code=1))

    def test_incomplete_or_different_main_is_not_a_confirmed_landing(self):
        self.landed(blob='f' * 40)
        self.solved()
        report = self.report(code=1)
        self.assertIn('identical file on main unconfirmed', report)
        self.assertIn('Recorded proof points 0', report)
        self.landed()
        self.gh[-1]['errors'] = [{'message': 'partial result'}]
        self.assertIn('Verified on main 0', self.report(code=1))

    def test_native_git_uses_one_live_tree_for_all_landed_receipts(self):
        self.bulk_rows()
        hashes = {PATH: self.proof['gitBlob'], REDUCTION: self.reduction['gitBlob']}
        repo = Path('partial-clone')
        with patch.object(check.on_main, 'native_main_tree',
                          return_value=(COMMIT, PARENT, hashes)) as native:
            output = self.report(ID, bulk=True, git_head=True, git_repo=repo)
        native.assert_called_once_with(sorted(hashes), git_repo=repo)
        check.on_main.gh_json.assert_not_called()
        self.assertIn('Upstream main ' + COMMIT, output)
        self.assertIn('Verified on main 2  Exact proof records 1  Recorded proof points 3', output)
        self.assertIn('Exact closure records 1  Recorded closure points 1', output)

    def test_native_tree_missing_or_different_proof_cannot_earn_credit(self):
        self.bulk_rows()
        for proof in (None, 'f' * 40):
            hashes = {REDUCTION: self.reduction['gitBlob']}
            if proof:
                hashes[PATH] = proof
            with self.subTest(proof=proof), patch.object(
                    check.on_main, 'native_main_tree', return_value=(COMMIT, PARENT, hashes)):
                output = self.report(ID, code=1, bulk=True, git_head=True)
                self.assertIn('identical file on main unconfirmed', output)
                self.assertIn('Verified on main 1  Exact proof records 0', output)
                self.assertIn('Exact closure records 1', output)
        check.on_main.gh_json.assert_not_called()

    def test_native_git_unknown_or_malformed_tree_does_not_confirm_a_landing(self):
        self.bulk_rows()
        for tree in (None, ('bad', PARENT, {}), (COMMIT, PARENT, {PATH: 'bad'}),
                     (COMMIT, PARENT, {'unrequested': COMMIT}), (COMMIT, PARENT, [])):
            with self.subTest(tree=tree), patch.object(
                    check.on_main, 'native_main_tree', return_value=tree):
                output = self.report(ID, code=1, bulk=True, git_head=True)
                self.assertIn('Verified on main 0', output)
                self.assertNotIn('Recorded proof points', output)
        check.on_main.gh_json.assert_not_called()

    def test_native_git_skips_remote_for_pending_receipts(self):
        with patch.object(check.on_main, 'native_main_tree') as native:
            output = self.report(ID, bulk=True, git_head=True)
        native.assert_not_called()
        self.assertIn('Pending 2  Verified on main 0', output)

    def test_no_false_negative_for_an_unread_solution_list(self):
        self.landed()
        self.problem['unread'] = 'accepted proofs'
        self.assertIn('solution records unavailable', self.report(code=1))

    def test_bad_receipt_or_unverified_data_do_not_pass(self):
        for row, update in ((self.lookup, {'seq': 3}), (self.lookup, {'submission': 'wrong'}),
                            (self.lookup, {'handle': 'other'}), (self.lookup, {'path': 'proofs/other.lean'}),
                            (self.submission, {'state': 'dry'}), (self.submission, {'handle': 'other'}),
                            (self.submission, {'files': 3}), (self.submission, {'manifest': 'bad'}),
                            (self.proof, {'handle': 'other'}), (self.proof, {'submission': 'b' * 24}),
                            (self.proof, {'seq': 2}), (self.proof, {'seq': True}), (self.proof, {'seq': 3}),
                            (self.proof, {'path': '../other'}), (self.proof, {'gitBlob': COMMIT}),
                            (self.proof, {'sha256': 'x' * 64})):
            with self.subTest(update=update), patch.dict(row, update):
                self.assertIn('Receipts matched 0', self.report(code=1))

    def test_local_changes_require_review(self):
        (site.ROOT / PATH).write_bytes(b'different')
        report = self.report(code=1)
        self.assertIn('differ from receipt', report)
        self.assertIn('Receipts matched 1  Pending 1', report)

    def test_repair_after_rejection_preserves_the_landed_sibling(self):
        (site.ROOT / PATH).write_bytes(b'repaired')
        self.proof['state'] = 'rejected'
        self.reduction.update(state='landed', landed=COMMIT)
        self.github(ref={'target': {'oid': COMMIT}})
        self.github(p0={'__typename': 'Blob', 'oid': self.reduction['gitBlob']})
        report = self.report(code=1)
        self.assertIn('REVIEW rejected', report)
        self.assertIn('Receipts matched 1  Pending 0  Verified on main 1', report)

    def test_refused_or_unknown_files_are_never_counted_as_pending(self):
        self.proof.update(state='rejected', reason='earlier PR')
        self.reduction.update(state='new state')
        report = self.report(code=1)
        self.assertIn('REJECTED  earlier PR', report)
        self.assertIn('Pending 0', report)

    def replacement(self, *, archive=True, seq=3, path=PATH):
        body = b'-- repaired\n'
        if archive:
            subprocess.run(['git', 'init', '-q', '--object-format=sha1'], cwd=site.ROOT, check=True)
            oid = subprocess.check_output(['git', 'hash-object', '-w', '--stdin'], cwd=site.ROOT, input=CONTENT)
            self.assertEqual(oid.decode().strip(), self.proof['gitBlob'])
        self.proof.update(state='rejected', reason='timeout')
        (site.ROOT / PATH).write_bytes(body)
        (site.ROOT / path).write_bytes(body)
        batch = 'd' * 24
        row = dict(self.proof, state='queued', seq=seq, path=path, submission=batch, reason=None,
                   gitBlob=site.blob_sha(body), sha256=hashlib.sha256(body).hexdigest())
        self.reads[site.SITE + '/api/submissions/' + batch] = dict(
            self.submission, id=batch, accepted=1, files=1, receipts=[row],
            manifest=site.build({path: body}, 'owner', 'a', 'm')[0])
        return row

    def test_only_a_verified_repair_supersedes_a_rejection(self):
        row = self.replacement()
        batch = row['submission']
        for refs in ((ID, batch), (batch, ID), (batch, '1', batch)):
            report = self.report(*refs, bulk=True)
            self.assertIn('REJECTED  timeout  superseded by #3 (old bytes verified in Git)', report)
            self.assertIn('Superseded rejections 1', report)
            self.assertIn('Receipts matched 2  Pending 2  Verified on main 0', report)
        self.assertIn('REVIEW rejected', self.report(code=1))
        row.update(state='claimed')
        self.assertIn('superseded by #3', self.report(ID, batch))
        row.update(state='landed', landed=COMMIT)
        self.github(ref={'target': {'oid': COMMIT}})
        self.github(p0={'__typename': 'Blob', 'oid': row['gitBlob']})
        report = self.report(ID, batch)
        self.assertIn('Receipts matched 2  Pending 1  Verified on main 1', report)
        self.assertIn('Exact proof records 0', report)
        self.github(ref={'target': {'oid': COMMIT}})
        self.github(p0=None)
        self.assertIn('REVIEW site reports landed', self.report(ID, batch, code=1))

    def test_missing_original_or_changed_checkout_needs_review(self):
        row = self.replacement(archive=False)
        self.assertIn('REVIEW rejected', self.report(ID, row['submission'], code=1))
        row = self.replacement()
        (site.ROOT / PATH).write_bytes(b'changed')
        self.assertIn('REVIEW rejected', self.report(ID, row['submission'], code=1))

    def test_unrelated_or_ambiguous_proofs_are_not_repairs(self):
        row = self.replacement(path='proofs/another.lean')
        self.assertIn('REVIEW rejected', self.report(ID, row['submission'], code=1))
        row = self.replacement(archive=False)
        batch = row['submission']
        self.proof.update(seq=5)
        self.assertIn('REVIEW rejected', self.report(ID, batch, code=1))
        self.proof.update(seq=1)
        other = 'e' * 24
        self.reads[site.SITE + '/api/submissions/' + other] = dict(
            self.reads[site.SITE + '/api/submissions/' + batch], id=other,
            receipts=[dict(row, submission=other, seq=4)])
        self.assertIn('REVIEW rejected', self.report(ID, batch, other, code=1))

    def test_invalid_transitions_and_unverified_bytes_are_never_excused(self):
        row = self.replacement()
        for item, change in ((self.proof, {'state': 'queued'}), (self.proof, {'landed': COMMIT}),
                             (row, {'state': 'rejected'}), (row, {'state': 'landed', 'landed': 'bad'}),
                             (row, {'landed': COMMIT}), (row, {'handle': 'other'})):
            with self.subTest(change=change), patch.dict(item, change):
                self.assertNotIn('superseded by', self.report(ID, row['submission'], code=1))
        for item, batch in ((self.proof, self.submission),
                            (row, self.reads[site.SITE + '/api/submissions/' + row['submission']])):
            digest = item['sha256']
            with patch.dict(item, sha256='0' * 64), patch.dict(
                    batch, manifest=batch['manifest'].replace(digest, '0' * 64)):
                self.assertIn('REVIEW rejected', self.report(ID, row['submission'], code=1))
        with patch.object(subprocess, 'check_output', return_value=b'5000000') as cat:
            self.assertIn('REVIEW rejected', self.report(ID, row['submission'], code=1))
            cat.assert_called_once()
