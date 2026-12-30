from contextlib import redirect_stderr, redirect_stdout
import csv
import datetime as dt
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

import check_held_steps as check
from on_main import blob_id


def hold(step='x.R1.H1.R2.H1', entry='pull/1'):
    return dict(view='held', profile_utc='2026-12-09T15:00:00Z', target=step, entry=entry,
                awarded='0', held='2')


def solution(step, n=1, polarity='proof'):
    return dict(problem_id=step, polarity=polarity, handle='someone', outcome='step',
                pr_url=f'https://lefttosolve.com/r/{n}#proofs/{step}.lean')


class HeldSteps(unittest.TestCase):
    groups = {
        'x.R1': ('x.R1.H1', 'x.R1.H2'),
        'x.R1.H1.R2': ('x.R1.H1.R2.H1', 'x.R1.H1.R2.H2'),
        'x.R1.H2.R1': ('x.R1.H2.R1.H1', 'x.R1.H2.R1.H2'),
        'x.R1.H2.R2': ('x.R1.H2.R2.H1', 'x.R1.H2.R2.H2'),
    }
    one_side = {'x.R1.H1.R2.H1', 'x.R1.H1.R2.H2'}
    all_files = one_side | {'x.R1.H2.R2.H1', 'x.R1.H2.R2.H2'}

    def result(self, files=all_files, public=None):
        data = {} if public is None else public
        result, required = check.compare([hold()], data, self.groups, files)
        self.assertEqual(len(result), 1)
        self.assertEqual(required, self.one_side | {'x.R1.H1', 'x.R1.H2'})
        return result[0]

    def test_follow_exact_ancestry_even_with_different_winner(self):
        public = {key: solution(key, i + 1) for i, key in enumerate(sorted(self.one_side))}
        public.update({key: solution(key, i + 3) for i, key in enumerate(self.groups['x.R1'])})
        row = self.result(public=public)
        self.assertEqual(row['entry'], 'pull/1')
        self.assertEqual(row['public_source'], 'r/1')
        self.assertEqual(row['public_handle'], 'someone')
        self.assertEqual(row['status'], 'Public steps complete')
        self.assertEqual(row['missing_public_steps'], '')

    def test_complete_reduction_with_missing_parent_entry(self):
        public = {key: solution(key) for key in self.one_side | {'x.R1.H1'}}
        row = self.result(public=public)
        self.assertEqual(row['status'], 'Complete files')
        self.assertEqual(row['missing_public_steps'], 'x.R1.H2')
        self.assertEqual(row['missing_file_steps'], '')

    def test_cannot_mix_alternatives(self):
        row = self.result(self.one_side | {'x.R1.H2.R1.H1', 'x.R1.H2.R2.H2'})
        self.assertEqual(row['status'], 'Missing steps')
        self.assertEqual(row['missing_file_steps'], 'x.R1.H2')

    def test_direct_proof_does_not_close_bypassed_reduction(self):
        row = self.result(self.one_side | {'x'}, {'x': solution('x', 5)})
        self.assertEqual(row['status'], 'Other route')
        self.assertEqual(row['root_record'], 'r/5')
        self.assertEqual(row['missing_file_steps'], 'x.R1.H2')

    def test_older_sibling_disproof_is_not_a_proof(self):
        keys = self.one_side | {'x.R1.H1', 'x.R1.H2'}
        public = {key: solution(key) for key in keys}
        public['x.R1.H2'] = solution('x.R1.H2', polarity='disproof')
        self.assertEqual(self.result(public=public)['missing_public_steps'], 'x.R1.H2')

    def test_inconsistent_snapshots_stop_the_audit(self):
        with self.assertRaisesRegex(ValueError, 'snapshots'):
            self.result(self.one_side, {'x.R1.H2': solution('x.R1.H2')})
        with self.assertRaisesRegex(ValueError, 'snapshots'):
            self.result(set())

    def test_missing_ancestor_and_invalid_child_stop_the_audit(self):
        for step in ('x.R1.H1.R3.H1', 'x.R1.H1.R2.H3', 'x.R2.H1'):
            with self.subTest(step=step), self.assertRaisesRegex(ValueError, 'No verified'):
                check.required(step, self.groups)

    def test_full_public_snapshot_required(self):
        base = dict(count=1, solved=[solution('x')], byOutcome={'step': 1})
        self.assertEqual(set(check.public_index(base)), {'x'})
        for data in (dict(base, count=2), dict(base, byOutcome={'step': 2}),
                     dict(base, solved=base['solved'] * 2, count=2, byOutcome={'step': 2})):
            with self.assertRaises(ValueError):
                check.public_index(data)

    def test_profile_requires_positive_hold_and_utc_date(self):
        good = hold()
        self.assertEqual(check.held_rows([good]), [good])
        for bad in (dict(good, awarded=1), dict(good, held='0'), dict(good, view='paid'),
                    dict(good, profile_utc='2026-12-09T15:00:00+02:00'),
                    dict(good, target='x'), dict(good, target='x.R1.H1.extra'),
                    dict(good, target='.R1.H1'), dict(good, target='x..R1.H1'),
                    dict(good, entry='pull/'), good):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check.held_rows([good, bad])

    def test_match_reduction_blobs_across_directories(self):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / 'reductions').mkdir()
            (d / 'sparse/reductions').mkdir(parents=True)
            red = 'reductions/x.R1.lean'
            data = ('def H1 : Prop := True\n\ndef H2 : Prop := True\n\n'
                    'theorem main : H1 → H2 → type_of% @OMA.S_x.main := by\n'
                    '  exact fun _ _ => True.intro\n').encode()
            (d / red).write_bytes(data)
            (d / 'sparse' / red).write_bytes(data + b'-- stale')
            tree = {red: blob_id(data), 'proofs/x.R1.H2.lean': '0' * 40,
                    'reductions/y.R1.lean': '0' * 40, 'proofs/x2.R1.H1.lean': '0' * 40}
            with self.assertRaisesRegex(ValueError, 'stale'):
                check.routes(tree, [d / 'sparse'], {'x'})
            groups, files = check.routes(tree, [d / 'sparse', d], {'x'})
            self.assertEqual(groups, {'x.R1': ('x.R1.H1', 'x.R1.H2')})
            self.assertEqual(files, {'x.R1.H2'})

    def test_reduction_url_and_receipt_fragments(self):
        record = solution('x.R1.H1')
        record['pr_url'] = 'https://github.com/lefttosolve2/open-math-agents/pull/42#closed'
        self.assertEqual(check.source(record), 'pull/42')
        self.assertEqual(check.source(solution('x.R1.H1', 42)), 'r/42')
        record['pr_url'] = 'https://github.com/other/project/pull/42'
        with self.assertRaises(ValueError):
            check.source(record)

    def test_pinned_git_snapshot_with_date_filter(self):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)

            def git(*args):
                return subprocess.check_output(
                    ['git', '-C', str(d), *args], text=True).strip()

            git('init', '-q', '--initial-branch=main')
            root = 'Algebra.Group.test'
            target = root + '.R1.H1'
            (d / 'proofs').mkdir()
            (d / 'reductions').mkdir()
            (d / 'reductions' / (root + '.R1.lean')).write_text(
                'def H1 : Prop := True\n\ndef H2 : Prop := True\n\n'
                'theorem main : H1 → H2 → type_of% @OMA.S_Algebra_Group_test.main := by\n'
                '  exact fun _ _ => True.intro\n')
            (d / 'proofs' / (target + '.lean')).touch()
            git('add', 'proofs', 'reductions')
            rev = git('write-tree')
            # Use a commit so the CLI exercises the same lookup as a real checkout.
            rev = git('-c', 'user.name=Test', '-c', 'user.email=test@example.com',
                      'commit-tree', rev, '-m', 'test snapshot')
            # This extra proof is outside the pin.
            (d / 'proofs' / (root + '.R1.H2.lean')).touch()
            data = hold(target)
            with (d / 'profile').open('w', newline='') as stream:
                w = csv.DictWriter(stream, fieldnames=list(data), delimiter='\t')
                w.writeheader()
                w.writerow(data)
                w.writerow(dict(hold('unrelated.R1.H1'), profile_utc='2026-12-10T00:00:00Z'))
            (d / 'solutions').write_text(json.dumps(
                dict(count=1, solved=[solution(target)], byOutcome={'step': 1})))
            args = SimpleNamespace(profile=d / 'profile', solutions=d / 'solutions',
                                   repo=d, revision=rev, sources=[], date=dt.date(2026, 12, 9))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                check.run(args)
            rows = list(csv.DictReader(io.StringIO(out.getvalue()), delimiter='\t'))
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]['step_id'], target)
            self.assertEqual(rows[0]['missing_file_steps'], root + '.R1.H2')
            self.assertIn('2 required steps', err.getvalue())
            self.assertIn('1 incomplete on main', err.getvalue())
            args.revision = 'main'
            with self.assertRaisesRegex(ValueError, 'full upstream'):
                check.run(args)
