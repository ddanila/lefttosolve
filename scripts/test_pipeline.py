"""Offline checks for active time, lead filtering and queue observations."""
import datetime as dt
import hashlib
import json
import re
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
from urllib.parse import quote

import pace
import pipeline
import status

TARGET = 'proofs/mo-101.lean'
START = {'op': 'start', 'stage': 'fast', 'lane': 'root', 'target': TARGET, 'at': 100}
NOW = dt.datetime.fromtimestamp(1000, dt.timezone.utc)


class ArchiveReviews(unittest.TestCase):
    def test_only_visible_uncovered_untracked_paths(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'proofs').mkdir()
            (root / 'reductions').mkdir()
            paths = [TARGET, 'proofs/b.lean', 'proofs/c.lean', 'proofs/d.R1.H1.lean',
                     'reductions/e.R1.H2.R1.lean', 'reductions/f.R1.lean']
            for path in paths:
                (root / path).touch()
            tree = dict.fromkeys(['statements/mo-101.lean', 'statements/b.lean', 'proofs/b.lean',
                                  'proofs/e.lean', 'reductions/e.R1.lean', 'statements/f.lean'], 'sha')
            self.assertEqual(list(pipeline.archive_reviews(root, {TARGET}, tree)),
                             ['REVIEW reductions/f.R1.lean (parent statements/f.lean sha)'])

    def test_parent_exists_but_hypothesis_changed(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'proofs').mkdir()
            (root / 'proofs/a.R1.H3.lean').touch()
            parent = 'reductions/a.R1.lean'
            source = root / '.oma/upstream-lint' / parent
            source.parent.mkdir(parents=True)
            tree = {parent: 'stale'}

            def review():
                return next(pipeline.archive_reviews(root, set(), tree))

            self.assertIn('missing or stale', review())
            source.write_text('/- def H3 : Prop := True -/\ndef H30 : Prop := True')
            self.assertIn('missing or stale', review())
            tree[parent] = pipeline.on_main.blob_id(source.read_bytes())
            self.assertIn('no standard H3 declaration', review())
            source.write_text('def H3 : Prop := True')
            tree[parent] = pipeline.on_main.blob_id(source.read_bytes())
            self.assertTrue(review().startswith('REVIEW '))


class ChangedInputs(unittest.TestCase):
    def test_ranking_survives_history_failure(self):
        for error in (subprocess.TimeoutExpired('git', 30), subprocess.CalledProcessError(128, 'git')):
            with self.subTest(error=error), patch.object(pipeline, 'git', side_effect=error), \
                    patch('builtins.print') as log:
                self.assertEqual(pipeline.input_priority(['b', 'a'], ['c', 'b']), ['b', 'a', 'c'])
                log.assert_called_once()

    def test_history_supplements_snapshot_and_cached_paths(self):
        first, cached, extra = 'statements/a.lean', 'reductions/b.lean', 'statements/c.lean'
        rows = [f'A\t{cached}', 'M\tstatements/changed.lean', 'D\treductions/old.lean',
                'A\tproofs/d.lean', f'A\t{first}', f'A\t{extra}']
        with patch.object(pipeline, 'git', return_value='\n'.join(rows)) as log:
            self.assertEqual(pipeline.input_priority([first], [cached]), [first, cached, extra])
            self.assertIn('-100', log.call_args.args)
            self.assertIn('--first-parent', log.call_args.args)
            self.assertIn('--diff-merges=first-parent', log.call_args.args)
            self.assertNotIn('--', log.call_args.args)

    def test_covered_reduction_does_not_hide_uncovered_input(self):
        path = 'reductions/Erdos940.erdos_940.variants.three_powerful.R2.H3.R2.lean'
        proof = 'proofs/Erdos940.erdos_940.variants.three_powerful.R2.H3.lean'
        other = 'reductions/mo-101.R1.lean'
        changes = [path, other, 'reductions/mo-102.R1.lean']
        self.assertEqual(pipeline.changed_input_lines(changes, {proof}, 1),
                         ['INPUT ' + other, f'COVERED {path} by {proof}'])

    def test_root_covers_descendants_but_sibling_does_not(self):
        root = 'statements/mo-101.lean'
        nested = 'reductions/mo-101.R1.H2.R1.lean'
        changes = [root, nested]
        self.assertEqual(pipeline.changed_input_lines(changes, {TARGET}, 2),
                         [f'COVERED {p} by {TARGET}' for p in changes])
        sibling = 'proofs/mo-101.R1.H1.lean'
        self.assertEqual(pipeline.changed_input_lines(changes, {sibling}, 2),
                         ['INPUT ' + p for p in changes])


class StatementCorrections(unittest.TestCase):
    def test_confirmed_editions_replace_only_old_leads_and_their_steps(self):
        tree = {'statements/mo-101.lean': 'parent', 'reductions/mo-101.R1.lean': 'old',
                'reductions/mo-101-c3.R1.lean': 'latest'}
        with TemporaryDirectory() as tmp:
            cache = Path(tmp) / 'statements'
            cache.mkdir()
            for name, first in [('mo-101-c2', '-- corrects: mo-101\r\n'),
                                ('mo-101-c3', '-- corrects: mo-101-c2\n')]:
                data = first.encode() + b'import Mathlib\n'
                sha = pipeline.on_main.blob_id(data)
                tree[f'statements/{name}.lean'] = sha
                (cache / sha).write_bytes(data)
            links = pipeline.statement_corrections(tree, cache)
        new = 'proofs/mo-101-c3.lean'
        self.assertEqual(links, {TARGET: new, 'proofs/mo-101-c2.lean': new})
        leaves = [(f'proofs/{n}.R1.H1.lean', f'reductions/{n}.R1.lean', True, 30)
                  for n in ('mo-101', 'mo-101-c3')]
        self.assertEqual(pipeline.rank(tree, {}, leaves, set(), links.keys()),
                         [[new], ['proofs/mo-101-c3.R1.H1.lean']])
        tree[new] = 'landed'
        self.assertEqual(pipeline.rank(tree, {}, leaves, set(), links.keys()), [[], []])
        records = {TARGET: {'stage': 'waiting', 'competition': 'rival', 'pr': 37},
                   'reductions/mo-101.R1.H1.R2.lean': {'stage': 'checked'}}
        reviews = list(pipeline.filing_reviews(records, tree, links))
        self.assertEqual(len(reviews), 2)
        for line, path in zip(reviews, records, strict=True):
            self.assertIn(path, line)
            self.assertIn(new, line)
        self.assertIn('#37', reviews[0])
        self.assertNotIn(TARGET, tree)

    def test_suffix_alone_cannot_supersede_a_problem(self):
        with TemporaryDirectory() as tmp:
            cache = Path(tmp) / 'statements'
            cache.mkdir()
            tree = {'statements/mo-101.lean': 'parent'}
            for key, header in [('mo-101-c2', 'import Mathlib\n-- corrects: mo-101\n'),
                                ('mo-101-c3', '-- corrects: mo-101\n'),
                                ('other-c2', '-- corrects: other\n'),
                                ('mo-101-c1', '-- corrects: mo-101\n'),
                                ('mo-101-c02', '-- corrects: mo-101\n'),
                                ('mo-101-c100', '-- corrects: mo-101-c99\n')]:
                raw = header.encode()
                sha = pipeline.on_main.blob_id(raw)
                (cache / sha).write_bytes(raw)
                tree[f'statements/{key}.lean'] = sha
            self.assertEqual(pipeline.statement_corrections(tree, cache), {})

    def test_stale_statement_does_not_hide_parent_and_live_fetch_is_pinned(self):
        raw = b"-- corrects: base-c2\nimport Mathlib\n"
        sha = pipeline.on_main.blob_id(raw)
        tree = {'statements/base-c2.lean': 'base', 'statements/base-c2-c2.lean': sha}
        with TemporaryDirectory() as tmp, patch('builtins.print') as warn, \
                patch.object(pipeline.on_main, 'bounded_read', return_value=None), \
                patch.object(pipeline.on_main, 'pinned_raw_blobs', return_value={sha: raw}) as fetch:
            cache = Path(tmp) / 'statements'
            cache.mkdir()
            (cache / sha).write_bytes(raw + b' ')
            self.assertEqual(pipeline.statement_corrections(tree, cache), {})
            fetch.assert_not_called()
            self.assertIn('base-c2-c2', str(warn.call_args))
            self.assertEqual(pipeline.statement_corrections(tree, cache, revision='a' * 40),
                             {'proofs/base-c2.lean': 'proofs/base-c2-c2.lean'})
            fetch.assert_called_once_with('a' * 40, {'statements/base-c2-c2.lean': sha}, partial=True)
            self.assertEqual((cache / sha).read_bytes(), raw)

    def test_archive_edition_and_leaf_do_not_exclude_parent(self):
        text = ('| [MO 101-c2](url) | reason |\n'
                '| [arxiv-2401.23456-c13.R1.H3](url) | reason |\n'
                '| [oeis-a000001-c2.R1.H1](url) | reason |\n'
                '| [MSE 456-C2](url) | reason |\n')
        self.assertEqual(pipeline.excluded(text), {
            'proofs/mo-101-c2.lean', 'proofs/arxiv-2401.23456-c13.R1.H3.lean',
            'proofs/oeis-a000001-c2.R1.H1.lean', 'proofs/mse-456-c2.lean'})

    def test_ordinary_numbered_suffix_is_part_of_the_archived_id(self):
        names = ('mo-123-c1', 'mo-123-c02', 'mo-123-c100', 'mo-123-c2-c2')
        text = ''.join(f'| [{name}](url) | reason |\n' for name in names)
        self.assertEqual(pipeline.excluded(text), {f'proofs/{name}.lean' for name in names})


class OfflineSnapshot(unittest.TestCase):
    url = 'https://github.com/lefttosolve2/open-math-agents.git'

    def test_prefers_newer_lint_tracking_ref(self):
        with patch.object(pipeline, 'git', side_effect=[
                self.url, '90 old', self.url, '100 new']), patch.object(
                pipeline.on_main, 'snapshot_tree', return_value={'path': 'blob'}) as read:
            self.assertEqual(pipeline.snapshot(False), ('new', {'path': 'blob'}))
            self.assertEqual(read.call_args.args[:2], (pipeline.ROOT / '.oma/upstream-lint', 'new'))

    def test_missing_new_tree_falls_back_without_mixing(self):
        with patch.object(pipeline, 'git', side_effect=[
                self.url, '100 new', self.url, '90 old']), patch.object(
                pipeline.on_main, 'snapshot_tree', side_effect=[None, {'file': 'abc'}]) as read:
            self.assertEqual(pipeline.snapshot(False), ('old', {'file': 'abc'}))
            self.assertEqual([call.args[1] for call in read.call_args_list], ['new', 'old'])

    def test_skips_fork_remote(self):
        with patch.object(pipeline, 'git', side_effect=[
                self.url, '90 old', 'https://github.com/ddanila/open-math-agents.git']), patch.object(
                pipeline.on_main, 'snapshot_tree', return_value={}) as read:
            self.assertEqual(pipeline.snapshot(False), ('old', {}))
            self.assertEqual(read.call_args.args[:2], (pipeline.REPO, 'old'))


class Clock(unittest.TestCase):
    def test_explicit_pauses_and_window_clipping(self):
        events = [START, {'op': 'pause', 'at': 200}, {'op': 'resume', 'at': 3000}]
        self.assertEqual(pace.current(events[:2], 2100)['elapsed'], 100)
        self.assertEqual(pace.current(events, 3800)['elapsed'], 900)
        self.assertEqual(pace.totals(events, 150, 3800)[0], {'root': 850})
        self.assertIn('HALF-TIME', pace.warning(pace.current(events, 3800)))
        events.append({'op': 'half', 'note': 'only arithmetic remains', 'at': 3800})
        self.assertEqual(pace.warning(pace.current(events, 3801)), '')
        self.assertIn('TIME BOX OVER', pace.warning(pace.current(events, 4700)))

    def test_budget_boundaries(self):
        for stage, minutes in pace.LIMITS.items():
            job = pace.current([{**START, 'stage': stage}], 100 + 60 * minutes)
            self.assertIn('TIME BOX OVER', pace.warning(job))
        with self.assertRaises(ValueError):
            pace.validate(START, pace.current([START], 101))
        with self.assertRaises(ValueError):
            pace.validate({**START, 'stage': 'exceptional', 'note': ''}, None)

    def test_timer_status_does_not_use_wall_deadline(self):
        plan = f'## In progress\n**MO 101 — proving.** Timer: {TARGET} [Notes](x)\n'
        with patch.object(pace, 'read', return_value=[START]):
            self.assertIn('HALF-TIME', status.box_actions(plan, NOW)[0])
            self.assertEqual(status.unboxed_actions(plan, {'mo-101': (4, True, 40)}), [])
        with patch.object(pace, 'read', return_value=[]):
            self.assertIn('reconcile Timer', status.box_actions(plan, NOW)[0])

    def test_receipt_is_not_a_filing_and_singles_are_deduplicated(self):
        with TemporaryDirectory() as tmp:
            ledger = Path(tmp) / 'ledger'
            ledger.write_text(f'10\tnonce\t{TARGET}\ttaken\treceipt 1\n' * 2)
            self.assertEqual(len(pace.receipts(ledger, 0)), 1)
        events = [{'op': 'result', 'kind': 'eligible', 'target': TARGET, 'at': 10}]
        self.assertEqual(pace.totals(events, 0, 1000)[3], {})
        events = pace.with_singles(events, f'- `{TARGET}` #5, 1970-01-01 00:01 UTC, receipt 1\n' * 2)
        _, outcomes, eligible, filed = pace.totals(events, 0, 1000)
        self.assertEqual(outcomes['filed'], {TARGET})
        self.assertEqual(filed[TARGET] - eligible[TARGET], 50)
        self.assertEqual([pace.category(p) for p in (TARGET, 'proofs/x.R2.H1.lean', 'reductions/x.R1.lean')],
                         ['root', 'leaf', 'reduction'])


class LiveSnapshot(unittest.TestCase):
    def setUp(self):
        cache = self.enterContext(TemporaryDirectory())
        self.enterContext(patch.object(pipeline, 'CACHE', Path(cache) / 'pipeline.json'))
        self.api = {}
        self.commit = '1' * 40
        self.blob = 'a' * 40
        self.leaf = self.tree({'a.lean': self.blob})
        data = self.tree({'catalog.json': self.blob, 'settled_elsewhere': self.tree({'qa.json': self.blob})})
        self.root = self.tree({'data': data, 'proofs': self.leaf, 'reductions': self.leaf,
                               'statements': self.leaf, 'unrelated': self.tree({'b': self.blob})})
        self.api['main'] = {'object': {'sha': self.commit}}
        self.api[self.commit] = {'sha': self.commit, 'tree': {'sha': self.root}}

    def tree(self, entries):
        items = []
        raw = b''
        for name, sha in sorted(entries.items()):
            mode, kind = ('040000', 'tree') if sha in self.api else ('100644', 'blob')
            items.append(dict(path=name, mode=mode, type=kind, sha=sha))
            raw += (mode.lstrip('0') + ' ' + name + '\0').encode() + bytes.fromhex(sha)
        digest = hashlib.sha1(f'tree {len(raw)}\0'.encode() + raw).hexdigest()
        self.api[digest] = dict(sha=digest, truncated=False, tree=items)
        return digest

    def read(self, path, **kwargs):
        return self.api[path.rsplit('/', 1)[-1]]

    def test_native_success_avoids_api(self):
        with patch.object(pipeline.on_main, 'native_main_tree', return_value=(self.commit, self.root, {})), \
                patch.object(pipeline.on_main, 'gh_json') as api:
            self.assertEqual(pipeline.snapshot(True), (self.commit, {}))
            api.assert_not_called()

    def test_api_head_reuses_exact_local_commit_before_large_tree_reads(self):
        tree = {'proofs/a.lean': self.blob}
        for index in (0, 1):
            replies = [None] * index + [(self.commit, self.root, tree)]
            with self.subTest(index=index), patch.object(
                    pipeline.on_main, 'reuse_live_git_tree', side_effect=replies) as reuse, \
                    patch.object(pipeline.on_main, 'gh_json', side_effect=self.read) as api:
                self.assertEqual(pipeline.api_snapshot(), (self.commit, tree))
                api.assert_called_once()
                self.assertTrue(api.call_args.args[0].endswith('/ref/heads/main'))
                for call, repo in zip(reuse.call_args_list,
                                      (pipeline.ROOT / '.oma/upstream-lint', pipeline.REPO)):
                    self.assertEqual(call.args, (repo, (*pipeline.on_main.EXACT_FOLDERS,
                                                        *pipeline.REVIEW, pipeline.CATALOG)))
                    self.assertEqual(call.kwargs, {'revision': self.commit})

    def test_fallback_pins_head_and_only_reads_relevant_paths(self):
        with patch.object(pipeline.on_main, 'native_main_tree', return_value=None), \
                patch.object(pipeline.on_main, 'gh_json', side_effect=self.read) as api:
            expected = {f'{d}/a.lean': self.blob for d in pipeline.on_main.EXACT_FOLDERS}
            expected[pipeline.CATALOG] = self.blob
            expected['data/settled_elsewhere/qa.json'] = self.blob
            self.assertEqual(pipeline.snapshot(True), (self.commit, expected))
            calls = [c.args[0] for c in api.call_args_list]
            self.assertEqual(sum(p.endswith('/ref/heads/main') for p in calls), 1)
            self.assertTrue(calls[1].endswith('/commits/' + self.commit))
            self.assertTrue(calls[2].endswith('/trees/' + self.root))
            self.assertEqual(len(calls), 8)

    def test_fallback_never_clears_a_missing_or_partial_folder(self):
        original = self.api[self.leaf]
        for broken in (None, dict(original, truncated=True), dict(original, tree=[]),
                       dict(original, sha='f' * 40), dict(original, tree=[{}])):
            self.api[self.leaf] = broken
            with self.subTest(broken=broken), patch.object(pipeline.on_main, 'native_main_tree', return_value=None), \
                    patch.object(pipeline.on_main, 'gh_json', side_effect=self.read):
                with self.assertRaisesRegex(SystemExit, 'Live tree unavailable'):
                    pipeline.snapshot(True)

    def test_reuse_verified_subtree_without_live_commit(self):
        repo = pipeline.CACHE.parent
        (repo / '.git').mkdir()
        raw = f'100644 blob {self.blob}\ta.lean\0'.encode()
        with patch.object(pipeline, 'REPO', repo), patch.object(pipeline, 'ROOT', repo), \
                patch.object(pipeline.on_main, 'bounded_read', return_value=raw) as git, \
                patch.object(pipeline.on_main, 'gh_json') as api:
            self.assertEqual(pipeline.api_listing('git', self.leaf, None),
                             {'a.lean': ('blob', self.blob)})
            self.assertIn('--no-lazy-fetch', git.call_args.args[0])
            self.assertEqual(git.call_args.args[0][-1], self.leaf)
            api.assert_not_called()

    def test_partial_or_stale_local_listing_falls_back_to_api(self):
        repo = pipeline.CACHE.parent
        (repo / '.git').mkdir()
        raw = f'100644 blob {self.blob}\ta.lean\0'.encode()
        for bad in (None, b'', raw[:-1], raw.replace(b'a.lean', b'b.lean'), b'bad\0', b'\xff\0'):
            with self.subTest(bad=bad), patch.object(pipeline, 'REPO', repo), \
                    patch.object(pipeline, 'ROOT', repo), \
                    patch.object(pipeline.on_main, 'bounded_read', return_value=bad), \
                    patch.object(pipeline.on_main, 'gh_json', side_effect=self.read) as api:
                self.assertEqual(pipeline.api_listing('git', self.leaf, None),
                                 {'a.lean': ('blob', self.blob)})
                api.assert_called_once()

    def test_replay_cache_handles_cross_folder_moves_and_preserves_a_reused_name(self):
        cache = pipeline.CACHE.parent
        start = '2' * 40
        gone, moved = 'b' * 40, 'c' * 40
        pipeline.cache_native_listings(cache, {
            'proofs/from.lean': self.blob, 'proofs/old.lean': gone,
            'proofs/replaced.lean': gone, 'proofs/out.lean': moved,
        }, start)
        saved = cache / 'proofs.json.gz'
        changes = [
            dict(status='added', filename='proofs/from.lean', sha=moved),
            dict(status='renamed', filename='proofs/arrived.lean', sha=self.blob,
                 previous_filename='proofs/from.lean'),
            dict(status='removed', filename='proofs/old.lean'),
            dict(status='modified', filename='proofs/replaced.lean', sha=self.blob),
            dict(status='renamed', filename='other/out.lean', sha=moved,
                 previous_filename='proofs/out.lean'),
            dict(status='renamed', filename='proofs/in.lean', sha=moved,
                 previous_filename='external/in.lean'),
            dict(status='copied', filename='proofs/copy.lean', sha=moved,
                 previous_filename='proofs/in.lean'),
        ]
        files = {'from.lean': moved, 'arrived.lean': self.blob, 'replaced.lean': self.blob,
                 'in.lean': moved, 'copy.lean': moved}
        ref = self.tree(files)
        result = dict(status='ahead', merge_base_commit={'sha': start}, files=changes)
        with patch.object(pipeline.on_main, 'gh_json', return_value=result) as api:
            self.assertEqual(pipeline.api_listing('git', ref, saved, self.commit),
                             {k: ('blob', v) for k, v in files.items()})
            api.assert_called_once()
            self.assertIn(f'/compare/{start}...{self.commit}?', api.call_args.args[0])
        with pipeline.gzip.open(saved, 'rt') as f:
            self.assertEqual(json.load(f)['revision'], self.commit)

    def test_replay_splits_a_capped_comparison_and_shares_across_directories(self):
        start, mid = '2' * 40, '3' * 40
        cache = pipeline.CACHE.parent
        folders = pipeline.on_main.EXACT_FOLDERS
        pipeline.cache_native_listings(cache, {f'{d}/a.lean': 'd' * 40 for d in folders}, start)
        def diff(base, changes):
            return dict(status='ahead', merge_base_commit={'sha': base}, ahead_by=600, files=changes)
        partial = [dict(filename=f'else/{i}', status='added', sha=self.blob) for i in range(300)]
        responses = [
            diff(start, partial), {'data': {'repository': {'object': {'oid': mid}}}},
            diff(start, [dict(filename=f'{d}/a.lean', status='removed') for d in folders]),
            diff(mid, [dict(filename=f'{d}/a.lean', status='added', sha=self.blob) for d in folders]),
        ]
        def read(path, **kwargs):
            return responses.pop(0) if '/compare/' in path or path == 'graphql' else self.read(path)
        with patch.object(pipeline.on_main, 'gh_json', side_effect=read) as api:
            revision, tree = pipeline.api_snapshot(cache)
        self.assertEqual(revision, self.commit)
        self.assertEqual([tree[f'{d}/a.lean'] for d in folders], [self.blob] * len(folders))
        self.assertFalse(any(c.args[0].endswith('/' + self.leaf) for c in api.call_args_list))
        fields = next(c.kwargs['fields'] for c in api.call_args_list if c.args[0] == 'graphql')
        self.assertIn(self.commit + '~150', fields[1])
        self.assertEqual(responses, [])

    def test_incomplete_replay_and_truncated_api_leave_previous_cache_intact(self):
        cache = pipeline.CACHE.parent
        start = '2' * 40
        saved = cache / 'proofs.json.gz'
        pipeline.save_listing(saved, self.api[self.leaf])
        pipeline.CACHE.write_text(json.dumps({'commit': start}))
        original = saved.read_bytes()
        ref = self.tree({'a.lean': 'b' * 40, 'b.lean': self.blob})
        incomplete = dict(status='ahead', merge_base_commit={'sha': start},
                          files=[dict(status='modified', filename='proofs/a.lean', sha='b' * 40)])
        for bad in (None, incomplete, dict(incomplete, status='diverged'),
                    dict(incomplete, files=[None]), dict(incomplete, files=[dict(status='renamed')]),
                    dict(incomplete, merge_base_commit={'sha': self.commit})):
            replies = [bad, dict(self.api[ref], truncated=True)]
            with self.subTest(data=bad), patch.object(pipeline.on_main, 'gh_json', side_effect=replies):
                self.assertIsNone(pipeline.api_listing('git', ref, saved, self.commit))
                self.assertEqual(saved.read_bytes(), original)
        with patch.object(pipeline.on_main, 'gh_json', side_effect=[incomplete, self.api[ref]]):
            self.assertEqual(pipeline.api_listing('git', ref, saved, self.commit)['a.lean'],
                             ('blob', 'b' * 40))

    def test_bad_cache_or_revision_does_not_trigger_a_comparison(self):
        saved = pipeline.CACHE.parent / 'proofs.json.gz'
        ref = self.tree({'b.lean': self.blob})
        for overrides in (dict(sha='2' * 40), dict(revision=self.commit),
                          dict(revision='main'), dict(tree=[None])):
            data = dict(self.api[self.leaf], revision='2' * 40)
            data.update(overrides)
            pipeline.save_listing(saved, data)
            with self.subTest(data=data), patch.object(
                    pipeline.on_main, 'gh_json', side_effect=self.read) as api:
                self.assertEqual(pipeline.api_listing('git', ref, saved, self.commit),
                                 {'b.lean': ('blob', self.blob)})
                api.assert_called_once_with('git/trees/' + ref, timeout=45)

    def test_native_cache_revalidated_against_current_subtree(self):
        cache = pipeline.CACHE.parent / 'discovery-trees'
        tree = {f'{d}/a.lean': self.blob for d in pipeline.on_main.EXACT_FOLDERS}
        pipeline.cache_native_listings(cache, tree)
        with patch.object(pipeline.on_main, 'gh_json', side_effect=self.read) as api:
            self.assertEqual(pipeline.api_snapshot(cache)[0], self.commit)
            self.assertFalse(any(c.args[0].endswith(self.leaf) for c in api.call_args_list))
            changed = self.tree({'new.lean': self.blob})
            saved = cache / 'proofs.json.gz'
            listed = pipeline.api_listing('git', changed, saved)
            self.assertEqual(listed, {'new.lean': ('blob', self.blob)})
            api.reset_mock()
            self.assertEqual(pipeline.api_listing('git', changed, saved), listed)
            api.assert_not_called()
            saved.write_bytes(b'broken')
            self.assertEqual(pipeline.api_listing('git', changed, saved), listed)
            api.assert_called_once()

    def test_corrupt_cached_names_and_types_cannot_hide_files(self):
        original = self.api[self.leaf]
        for update in (dict(path='b.lean'), dict(type='tree'), dict(path='../x')):
            data = dict(original, tree=[dict(original['tree'][0], **update)])
            self.assertIsNone(pipeline.verified_listing(data, self.leaf))

    def test_wrong_commit_rejected_before_trees(self):
        self.api[self.commit]['sha'] = 'e' * 40
        with patch.object(pipeline.on_main, 'gh_json', side_effect=self.read) as api:
            self.assertIsNone(pipeline.api_snapshot())
            self.assertEqual(api.call_count, 2)


class Scan(unittest.TestCase):
    def test_catalog_only_matches_unreduced_open_roots_at_pinned_blob(self):
        raw = json.dumps({'problems': [
            {'id': name, 'kind': kind, 'lean': 'theorem x :  ∃ n, True'}
            for name, kind in [('A.x', 'open'), ('B', 'known'), ('C', 'open'),
                               ('D', 'open'), ('E', 'open'), ('F', 'open'), ('../G', 'open')]
        ]}).encode()
        tree = {pipeline.CATALOG: pipeline.on_main.blob_id(raw), 'proofs/C.lean': '',
                'reductions/D.R2.lean': '', 'statements/E.lean': ''}
        with patch.object(pipeline.on_main, 'fetch_blob', return_value=raw):
            self.assertEqual(pipeline.catalog_roots(tree, re.compile(': ∃'), {'proofs/F.lean'}),
                             {'proofs/A.x.lean': 'theorem x : ∃ n, True'})
            self.assertFalse(pipeline.catalog_roots(tree, re.compile('∀'), set()))
            tree[pipeline.CATALOG] = '0' * 40
            with self.assertRaises(SystemExit):
                pipeline.catalog_roots(tree, re.compile('.'), set())

    def test_nested_reduction_waits_for_exact_parent_and_checks_enclosing_proof(self):
        parent = 'reductions/mo-101.R1.H2.R3.lean'
        child = 'reductions/mo-101.R1.H2.R3.H2.R1.lean'
        records = {child: {'stage': 'checked', 'prerequisite': parent}}
        tree = {'reductions/mo-101.R1.lean': 'earlier'}
        self.assertEqual(list(pipeline.filing_reviews(records, tree)), [])
        tree[parent] = 'landed'
        review, = pipeline.filing_reviews(records, tree)
        self.assertIn(child, review)
        tree['proofs/mo-101.R1.H2.R3.H2.lean'] = 'other'
        self.assertEqual(list(pipeline.filing_reviews(records, tree)), [])


    def test_unreconciled_landings_repeat_for_legacy_and_explicit_prerequisites(self):
        parent = 'reductions/mo-101.R1.H2.R3.lean'
        child = 'proofs/mo-101.R1.H2.R3.H1.lean'
        with TemporaryDirectory() as tmp, patch.object(pipeline, 'ROOT', Path(tmp)):
            local = Path(tmp) / parent
            local.parent.mkdir()
            local.write_bytes(b'checked')
            tree = {parent: pipeline.on_main.blob_id(local.read_bytes())}
            records = {parent: {'stage': 'waiting'}, child: {'stage': 'checked',
                                                           'prerequisite': 'Receipt #42'}}
            for _ in range(2):
                merged, ready = pipeline.filing_reviews(records, tree)
                self.assertIn(parent, merged)
                self.assertIn(child, ready)
            local.write_bytes(b'different')
            self.assertEqual(list(pipeline.filing_reviews(records, tree)), [ready])
            del records[parent]
            records[child]['prerequisite'] = parent
            self.assertEqual(list(pipeline.filing_reviews(records, tree)), [ready])
            for extra in ({child: 'other'}, {TARGET: 'root'}, {'proofs/mo-101.R1.H2.lean': 'covered'}):
                self.assertEqual(list(pipeline.filing_reviews(records, tree | extra)), [])
            records[child]['competition'] = 'rival'
            self.assertEqual(list(pipeline.filing_reviews(records, tree)), [])


    def test_closure_pattern_filters_ranked_local_goals_before_paging(self):
        goals = dict(a='∃ x : ℕ, True', b='∀ x, False', wiki='∃ y', c='∃  \n z', skipped='∃ w')
        routes = [(k, 'parent', False, 10) for k in ('a', 'b', 'c', 'skipped')]
        ranked = ['wiki', 'b', 'c', 'a']
        result = pipeline.matching_closures(ranked, routes, goals, re.compile(r'^∃ [a-z]'))
        self.assertEqual(result, ['c', 'a'])

    def test_root_pattern_uses_ranked_pinned_statements_before_queue_checks(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'upstream-lint/statements'
            directory.mkdir(parents=True)
            tree = {}
            for name in ['open', 'merged', 'settled', 'stale', 'missing', 'comment', 'body']:
                data = b'theorem main : True := by trivial'
                if name == 'comment':
                    data = '-- ∃ n : ℕ\n'.encode() + data
                elif name == 'body':
                    data += ' -- ∃ n : ℕ'.encode()
                else:
                    data = 'theorem main :\n   ∃ n : ℕ, n = 2 :=\n  by sorry'.encode()
                data = f'-- {name}\n'.encode() + data
                tree[f'statements/{name}.lean'] = pipeline.on_main.blob_id(data)
                if name != 'missing':
                    (directory / f'{name}.lean').write_bytes(data + (b' ' if name == 'stale' else b''))
            tree['proofs/merged.lean'] = 'merged'
            roots, _ = pipeline.rank(tree, {}, [], set(), {'proofs/settled.lean'})
            with patch.object(pipeline.on_main, 'native_blobs', side_effect=AssertionError):
                self.assertEqual(pipeline.matching_roots(
                    roots, tree, re.compile('∃ n : ℕ'), Path(tmp) / 'statements'), ['proofs/open.lean'])

    def test_partial_raw_discovery_keeps_only_verified_statements(self):
        tree = {f'statements/mo-{i}.lean': pipeline.on_main.blob_id(str(i).encode())
                for i in range(100, 115)}
        paths = [p.replace('statements/', 'proofs/') for p in tree]
        with TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'native_blobs', return_value=None), \
                patch.object(pipeline.on_main, 'bounded_read') as read:
            cache = Path(tmp)
            read.side_effect = lambda cmd, **kw: b'101' if cmd[0] == 'curl' else b''
            result = pipeline.discovery.sources(tree, paths, cache, True, revision='a' * 40)
            self.assertEqual(result, {TARGET: '101'})
            self.assertEqual(read.call_count, 13)
            self.assertIn('/' + 'a' * 40 + '/statements/mo-101.lean', read.call_args_list[2].args[0][-1])
            read.reset_mock()
            self.assertEqual(pipeline.discovery.sources(tree, paths, cache, False, revision='a' * 40), result)
            read.assert_not_called()

    def test_statement_checkout_fallback_requires_exact_blob(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            source = directory / 'upstream-lint/statements/mo-101.lean'
            source.parent.mkdir(parents=True)
            source.write_bytes(b'checked')
            tree = {'statements/mo-101.lean': pipeline.on_main.blob_id(b'checked')}
            with patch.object(pipeline.on_main, 'native_blobs') as fetch:
                self.assertEqual(pipeline.discovery.sources(tree, [TARGET], directory / 'cache', True),
                                 {TARGET: 'checked'})
                fetch.assert_not_called()
            source.write_bytes(b'stale')
            self.assertEqual(pipeline.discovery.sources(tree, [TARGET], directory / 'cache', False), {})

    def test_pending_routes_need_every_sibling_and_pinned_bytes(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'reductions').mkdir()
            tree = {}
            for suffix, target in [('R1', 'type_of% @Target.main'),
                                   ('R1.H2.R1', 'OMA.R_mo_101_R1.H2')]:
                path = f'reductions/mo-101.{suffix}.lean'
                raw = ('def H1 : Prop := P\ndef H2 : Prop := Q\n'
                       f'theorem main : H1 → H2 → {target} := by ...').encode()
                (directory / path).write_bytes(raw)
                tree[path] = pipeline.on_main.blob_id(raw)
            leaf = 'proofs/mo-101.R1.H2.R1.H2.lean'
            found = {'proofs/mo-101.R1.H1.lean': 20, leaf: 21,
                     'reductions/mo-101.R1.H2.R1.H1.R1.lean': 22}

            def pending():
                return pipeline.pending_routes(tree, directory, [leaf], found)

            self.assertNotIn(TARGET, pending())
            tree['proofs/mo-101.R1.H2.R1.H1.lean'] = 'present'
            self.assertEqual(pending()[TARGET], [20, 21])
            self.assertNotIn(leaf, tree)
            tree[leaf] = 'present'
            self.assertEqual(pending()[TARGET], [20])
            tree[path] = 'changed'
            self.assertNotIn(TARGET, pending())

    def test_one_leaf_competition_follows_only_pinned_closure_routes(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'reductions').mkdir()
            parent = 'reductions/mo-101.R1.lean'
            nested = 'reductions/mo-101.R1.H2.R1.lean'
            child = 'proofs/mo-101.R1.H2.lean'
            leaf = 'proofs/mo-101.R1.H2.R1.H2.lean'
            pending = 'reductions/mo-101.R1.H2.R1.H2.R1.lean'
            tree = {}
            for path, target in [(parent, 'type_of% @Target.main'), (nested, 'OMA.R_mo_101_R1.H2')]:
                raw = ('def H1 : Prop := P\ndef H2 : Prop := Q\n'
                       f'theorem main : H1 → H2 → {target} := by ...').encode()
                (directory / path).write_bytes(raw)
                tree[path] = pipeline.on_main.blob_id(raw)

            def routes():
                closing = {}
                list(pipeline.local_routes(tree, directory, {}, {child, leaf}, set(), closing))
                return closing

            tree['proofs/mo-101.R1.H2.R1.H1.lean'] = 'present'
            self.assertEqual(routes(), {})  # Two unresolved top-level obligations.
            tree['proofs/mo-101.R1.H1.lean'] = 'present'
            closing = routes()
            self.assertEqual(closing, {TARGET: {child, leaf}, child: {leaf}})
            for path in (TARGET, child):
                checks = pipeline.competition_checks(path, tree, {}, closing)
                self.assertEqual(checks.count(leaf), 1)
                self.assertNotIn(nested, checks)
                self.assertIn(pending, checks)
                prs = dict.fromkeys(checks)
                receipts = dict.fromkeys(checks, 'no pending receipt')
                classify = pipeline.discovery.classify
                self.assertEqual(classify(path, receipts, prs, {}, checks), 'screen')
                del receipts[pending]
                self.assertEqual(classify(path, receipts, prs, {}, checks), 'unknown')
                receipts[pending] = '#85923 @agent'
                self.assertIn('#85923', classify(path, receipts, prs, {}, checks))
                self.assertIn('PR #99', classify(path, {}, prs, {leaf: 99}, checks))
            tree[nested] = 'stale'
            self.assertEqual(routes(), {TARGET: {child}})
            tree[parent] = 'stale'
            self.assertEqual(routes(), {})

    def test_local_routes_scope_reused_names_to_reopened_namespace(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'reductions').mkdir()
            path = 'reductions/mo-101.R1.lean'
            ns = 'OMA.R_mo_101_R1'

            def scan(extra='', owner=ns):
                raw = (f'namespace {ns}\ndef H1 : Prop := P 1\ndef H2 : Prop := P 2\n'
                       f'end {ns}\nnamespace Helper\ndef H2 : Prop := Wrong\nend Helper\n'
                       f'namespace {owner}\n{extra}'
                       'theorem main : H1 → H2 → type_of% @Target.main := by ...\n'
                       f'end {owner}\n').encode()
                (directory / path).write_bytes(raw)
                tree = {path: pipeline.on_main.blob_id(raw), 'proofs/mo-101.R1.H1.lean': 'present'}
                statements = {}
                list(pipeline.local_routes(tree, directory, statements, set(), set()))
                return statements

            self.assertEqual(scan(), {'proofs/mo-101.R1.H2.lean': 'P 2'})
            self.assertEqual(scan('def H2 : Prop := Duplicate\n'), {})
            self.assertEqual(scan(owner='Helper'), {})

    def test_local_routes_accept_h2_defined_before_h1(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'reductions').mkdir()
            path = 'reductions/mo-101.R1.lean'
            child = 'proofs/mo-101.R1.H2.lean'

            def scan(first='H2', args='H1 → H2', solved=False):
                raw = (f'def {first} : Prop := P 2\n'
                       'def H1 : Prop := H2 → P 1\n'
                       f'theorem main : {args} → type_of% @Target.main := by ...').encode()
                (directory / path).write_bytes(raw)
                tree = {path: pipeline.on_main.blob_id(raw), 'proofs/mo-101.R1.H1.lean': 'present'}
                if solved:
                    tree[child] = 'present'
                statements, completed = {}, set()
                list(pipeline.local_routes(tree, directory, statements, set(), completed))
                self.assertEqual(completed, {'proofs/mo-101.lean'} if solved else set())
                return statements

            self.assertEqual(scan(), {child: 'P 2'})
            self.assertEqual(scan(solved=True), {})
            self.assertEqual(scan(first='H1'), {})
            self.assertEqual(scan(first='H3'), {})
            self.assertEqual(scan(args='H1 → H1'), {})

    def test_local_routes_require_all_siblings_and_pinned_bytes(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'reductions').mkdir()
            tree = {}
            def branch(name, count=2, target='type_of% @Target.main'):
                path = f'reductions/{name}.lean'
                body = ''.join(f'def H{i} : Prop := P {i}\n' for i in range(1, count+1))
                body += 'theorem main : ' + ''.join(f'H{i} → ' for i in range(1, count+1))
                raw = (body + target + ' := by ...').encode()
                (directory / path).write_bytes(raw)
                tree[path] = pipeline.on_main.blob_id(raw)
                return path

            def scan(skip=()):
                statements, completed = {}, set()
                rows = list(pipeline.local_routes(tree, directory, statements, skip, completed))
                return {row[0]: statements[row[0]] for row in rows}, completed

            parent = branch('mo-101.R1', 3)
            nested = branch('mo-101.R1.H2.R1')
            tree['proofs/mo-101.R1.H1.lean'] = 'present'
            tree['proofs/mo-101.R1.H2.R1.H1.lean'] = 'present'
            self.assertEqual(scan()[0], {})
            tree['proofs/mo-101.R1.H3.lean'] = 'present'
            child = 'proofs/mo-101.R1.H2.lean'
            grandchild = 'proofs/mo-101.R1.H2.R1.H2.lean'
            self.assertEqual(scan()[0], {child: 'P 2', grandchild: 'P 2'})
            self.assertEqual(scan({child})[0], {grandchild: 'P 2'})
            branch('mo-101.R1.H2.R1', target='OMA.R_mo_101_R1.H20')
            self.assertEqual(scan()[0], {child: 'P 2'})
            branch('mo-101.R1.H2.R1', target='OMA.R_mo_101_R2.H2')
            self.assertEqual(scan()[0], {child: 'P 2'})
            branch('mo-101.R1.H2.R1', target='OMA.R_mo_101_R1.H2')
            self.assertEqual(scan()[0], {child: 'P 2', grandchild: 'P 2'})
            tree[grandchild] = 'present'
            self.assertEqual(scan(), ({}, {TARGET, child}))
            del tree[grandchild]
            tree[nested] = 'stale'
            self.assertEqual(scan()[0], {child: 'P 2'})
            branch('mo-101.R2')
            tree['proofs/mo-101.R2.H1.lean'] = tree['proofs/mo-101.R2.H2.lean'] = 'present'
            self.assertEqual(scan(), ({}, {TARGET}))
            del tree['proofs/mo-101.R2.H1.lean']
            del tree['proofs/mo-101.R2.H2.lean']
            (directory / parent).unlink()
            self.assertEqual(scan()[0], {})

    def test_shared_enclosing_pr_includes_reduction_and_children_only(self):
        reduction = 'reductions/mo-101.R1.lean'
        child = 'proofs/mo-101.R1.H1.lean'
        landed = 'proofs/mo-101.R1.H2.lean'
        tracked = [reduction, child, landed, 'proofs/mo-102.R1.H1.lean']
        with patch.object(pipeline.on_main, 'gh_json', return_value=None), \
                patch.object(pipeline.discovery, 'pending', return_value={TARGET: 123}) as pending, \
                patch('builtins.print') as report:
            pipeline.review_enclosing_prs(tracked, {landed, 'proofs/mo-102.lean'})
        self.assertEqual(pending.call_args.args[0], [TARGET])
        report.assert_called_once_with(f'REVIEW enclosing PR #123 on {TARGET} affects', reduction, child)

    def test_enclosing_feed_confuses_statement_with_proof(self):
        row = {'number': 123, 'state': 'OPEN', 'baseRefName': 'main', 'changedFiles': 1,
               'files': {'totalCount': 1, 'nodes': [{'path': 'statements/mo-101.lean'}]}}
        response = {'data': {'repository': {'p123': row}}}
        with (patch.object(pipeline.discovery, 'pending', return_value={TARGET: 123}),
              patch.object(pipeline.on_main, 'gh_json', return_value=response),
              patch('builtins.print') as report):
            pipeline.review_enclosing_prs(['proofs/mo-101.R1.H1.lean'], {})
            self.assertIn('Statement-only PR #123', report.call_args.args[0])
            for change in ({'changedFiles': 2}, {'state': 'CLOSED'}, {'baseRefName': 'other'},
                           {'files': {'totalCount': 1, 'nodes': [{'path': TARGET}]}}):
                response['data']['repository']['p123'] = {**row, **change}
                self.assertEqual(pipeline.statement_only_prs({TARGET: 123}), set())
            response['data']['repository']['p123'] = row
            response['errors'] = [{'message': 'incomplete'}]
            self.assertEqual(pipeline.statement_only_prs({TARGET: 123}), set())

    def test_empty_enclosing_feed_skips_github(self):
        with patch.object(pipeline.on_main, 'gh_json') as github:
            self.assertEqual(pipeline.statement_only_prs({TARGET: None}), set())
            github.assert_not_called()

    def test_fixed_windows_keep_positions_when_holds_expire(self):
        paths = [f'proofs/mo-{i}.lean' for i in range(100, 105)]
        args = SimpleNamespace(live=False, limit=2, offset=0, window=True)
        previous = {'blocks': {paths[0]: {'until': 101}}}
        with (TemporaryDirectory() as tmp,
              patch.object(pipeline, 'CACHE', Path(tmp) / 'pipeline.json'),
              patch.object(pipeline.discovery, 'proof_index', return_value={}),
              patch.object(pipeline.discovery, 'sources', return_value={}),
              patch.object(pipeline.discovery, 'assess', return_value={'score': 1})):
            first, _ = pipeline.shortlist([paths, []], {}, {}, args, previous, 100)
            args.offset = 2
            second, _ = pipeline.shortlist([paths, []], {}, {}, args, previous, 102)
        self.assertEqual([r['path'] for r in first], paths[1:2])
        self.assertEqual([r['path'] for r in second], paths[2:4])

    def test_stale_feed_still_blocks_verified_pr_without_clearing_unknowns(self):
        other = 'proofs/mo-102.lean'
        args = SimpleNamespace(live=True, pages=1, limit=2, offset=0, search_prs=True)
        with (TemporaryDirectory() as tmp,
              patch.object(pipeline, 'CACHE', Path(tmp) / 'pipeline.json'),
              patch.object(pipeline.discovery.batch_map, 'load', return_value={}),
              patch.object(pipeline.discovery, 'recent_files', return_value={}),
              patch.object(pipeline.discovery, 'proof_index', return_value={}),
              patch.object(pipeline.discovery, 'pending', return_value=None),
              patch.object(pipeline, 'queue', return_value={}),
              patch.object(pipeline.discovery, 'sources', return_value={}),
              patch.object(pipeline.discovery, 'assess', return_value={'score': 1}),
              patch.object(pipeline.discovery, 'search_files',
                           return_value=({TARGET: 123}, {TARGET, other})) as search,
              patch('builtins.print')):
            leads, blocks = pipeline.shortlist([[TARGET, other], []], {}, {}, args, {}, 100)
        search.assert_called_once_with([TARGET, other])
        self.assertIn('PR #123', blocks[TARGET]['reason'])
        self.assertEqual([(r['path'], r['screen']) for r in leads], [(other, 'unknown')])

    def test_incomplete_enclosing_lookup_warns(self):
        with patch.object(pipeline.discovery, 'pending', return_value=None), patch('builtins.print') as report:
            pipeline.review_enclosing_prs(['reductions/mo-101.R1.lean'], {})
        self.assertIn('incomplete', report.call_args.args[0])

    def test_settled_status_applies_to_descendants_but_claims_stay_visible(self):
        records = {
            'data/status_overrides.json': {'entries': [{'id': 'a', 'status': 'solved'},
                                                      {'id': 'b', 'status': 'claimed'}]},
            'data/settled_elsewhere.json': {'entries': {'c': {}}},
            'data/settled_elsewhere/scan.json': {'entries': {'d': {}}},
            'content/open_review.json': {'known': {'e': {}}, 'confirmed': {'f': {}}},
            'content/community_review.json': {'known': {'f': {}, 'g': {}}},
        }
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            tree = {}
            for name, data in records.items():
                raw = json.dumps(data).encode()
                (directory / name).parent.mkdir(parents=True, exist_ok=True)
                (directory / name).write_bytes(raw)
                tree[name] = pipeline.on_main.blob_id(raw)
            settled = pipeline.settled_roots(tree, directory)
            self.assertEqual(settled, {f'proofs/{i}.lean' for i in 'acdeg'})
            tree['content/open_review.json'] = 'f' * 40
            with patch.object(pipeline.on_main, 'bounded_read', return_value=None), patch('builtins.print'):
                self.assertEqual(pipeline.settled_roots(tree, directory), {f'proofs/{i}.lean' for i in 'acd'})
        paths = {f'statements/{i}.lean' for i in 'abcdefg'} | {'reductions/a.R1.H2.R1.lean'}
        leaves = [('proofs/a.R1.H2.R1.H1.lean', 'reductions/a.R1.H2.R1.lean', True, 5)]
        self.assertEqual(pipeline.rank(paths, {}, leaves, set(), settled),
                         [['proofs/b.lean', 'proofs/f.lean'], []])

    def test_desk_stops_affect_new_leads_only_on_their_own_branch(self):
        stops = 'data/settled_elsewhere/not_handed_out/list.json'
        raw = json.dumps({'entries': {'mo-123': {'kind': 'doubt'},
                                      'mo-222.R1.H1': {'kind': 'announced'}}}).encode()
        tree = {stops: pipeline.on_main.blob_id(raw)}
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / stops
            path.parent.mkdir(parents=True)
            path.write_bytes(raw)
            settled, paused = pipeline.lead_exclusions(tree, Path(tmp))
            self.assertEqual(settled, set())
            self.assertEqual(paused, {'proofs/mo-123.lean', 'proofs/mo-222.R1.H1.lean'})
        paths = {f'statements/{i}.lean' for i in ('mo-123', 'mo-123-c2', 'mo-222')}
        leaves = []
        for node in ('mo-123.R1.H2', 'mo-222.R1.H1.R2.H1', 'mo-222.R1.H2'):
            parent = 'reductions/' + node.rsplit('.', 1)[0] + '.lean'
            paths.add(parent)
            leaves.append((f'proofs/{node}.lean', parent, True, 10))
        roots, steps = pipeline.rank(paths, {}, leaves, set(), settled | paused)
        self.assertCountEqual(roots, ['proofs/mo-123-c2.lean', 'proofs/mo-222.lean'])
        self.assertEqual(steps, ['proofs/mo-222.R1.H2.lean'])

    def test_lost_desk_replies_exclude_only_the_exact_assignment_from_discovery(self):
        header = 'utc\ttarget\tkind\thttp\tresult\tcf_ray\n'
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            self.assertEqual(pipeline.uncertain_assignments(directory), set())
            (directory / 'old-desk.tsv').write_text(
                header + 't\tmo-123\troot\t503\t1102\tray\n'
                't\tmo-123-c2\troot\t503\tsteps_paused\t-\n'
                't\tmo-222\troot\t200\tassigned\t-\n'
                't\t../other\troot\t503\t1102\tray\n')
            (directory / 'new-desk.tsv').write_text(
                header + 't\tmo-222.R1.H1\tstep\t503\t1102\tray\n'
                't\tmo-222.R1.H2\tstep\t404\tunknown\t-\n')
            (directory / 'other-desk.tsv').write_text('target\thttp\tresult\nmo-222\t503\t1102\n')
            skip = pipeline.uncertain_assignments(directory)
        self.assertEqual(skip, {'proofs/mo-123.lean', 'proofs/mo-222.R1.H1.lean'})
        paths = {f'statements/{i}.lean' for i in ('mo-123', 'mo-123-c2', 'mo-222')}
        leaves = []
        for node in ('mo-123.R1.H2', 'mo-222.R1.H1', 'mo-222.R1.H1.R2.H1', 'mo-222.R1.H2'):
            parent = 'reductions/' + node.rsplit('.', 1)[0] + '.lean'
            paths.add(parent)
            leaves.append((f'proofs/{node}.lean', parent, True, 10))
        roots, steps = pipeline.rank(paths, {}, leaves, skip)
        self.assertCountEqual(roots, ['proofs/mo-123-c2.lean', 'proofs/mo-222.lean'])
        self.assertCountEqual(steps, ['proofs/mo-123.R1.H2.lean', 'proofs/mo-222.R1.H1.R2.H1.lean',
                                      'proofs/mo-222.R1.H2.lean'])

    def test_only_exact_verified_desk_list_can_pause_handouts(self):
        stops = 'data/settled_elsewhere/not_handed_out/list.json'
        raw = b'{"entries":{"mo-123":{"kind":"doubt"}}}'
        with (TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'fetch_blob', return_value=None),
              patch('builtins.print') as report):
            root = Path(tmp)
            path = root / stops
            path.parent.mkdir(parents=True)
            path.write_bytes(raw)
            path.with_name('notes.json').write_bytes(raw)
            extra = {stops.replace('list', 'notes'): pipeline.on_main.blob_id(raw)}
            self.assertEqual(pipeline.lead_exclusions({**extra, stops: 'f' * 40}, root), (set(), set()))
            report.assert_called_once_with('Incomplete local review data. Check upstream manually:', stops)
            invalid = b'{"entries":["mo-123"]}'
            path.write_bytes(invalid)
            self.assertEqual(pipeline.lead_exclusions({stops: pipeline.on_main.blob_id(invalid)}, root),
                             (set(), set()))
            self.assertEqual(report.call_count, 2)

    def test_stale_review_recovered_only_live_from_pinned_blobs(self):
        path = 'content/open_review.json'
        raw = b'{"known":{"landed":{}}}'
        sha = pipeline.on_main.blob_id(raw)
        tree = {path: sha}
        with TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'fetch_blob', return_value=None), \
                patch.object(pipeline.on_main, 'native_blobs') as native, \
                patch.object(pipeline.on_main, 'pinned_raw_blobs') as fallback, patch('builtins.print') as log:
            directory = Path(tmp)
            (directory / 'content').mkdir()
            (directory / path).write_bytes(b'{"known":{"old":{}}}')
            self.assertEqual(pipeline.settled_roots(tree, directory), set())
            native.assert_not_called()
            fallback.assert_not_called()
            native.return_value = {sha: raw}
            log.reset_mock()
            expected = {'proofs/landed.lean'}
            self.assertEqual(pipeline.settled_roots(tree, directory, revision='rev'), expected)
            fallback.assert_not_called()
            cached = directory / '.oma/review-cache' / sha
            self.assertEqual(cached.read_bytes(), raw)
            cached.unlink()
            native.return_value = None
            fallback.return_value = {sha: raw}
            self.assertEqual(pipeline.settled_roots(tree, directory, revision='rev'), expected)
            fallback.assert_called_once_with('rev', tree, partial=True)
            self.assertEqual(cached.read_bytes(), raw)
            cached.unlink()
            log.assert_not_called()
            fallback.return_value = {sha: b'{"known":{"wrong":{}}}'}
            self.assertEqual(pipeline.settled_roots(tree, directory, revision='rev'), set())
            log.assert_called_once_with('Incomplete local review data. Check upstream manually:', path)

    def test_partial_raw_review_keeps_verified_files_and_retries_only_missing(self):
        first = b'{"known":{"first":{}}}'
        second = b'{"known":{"second":{}}}'
        a, b = map(pipeline.on_main.blob_id, (first, second))
        tree = {'content/open_review.json': a, 'content/community_review.json': b}
        with TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'fetch_blob') as fetch, \
                patch.object(pipeline.on_main, 'native_blobs', return_value=None) as native, \
                patch.object(pipeline.on_main, 'pinned_raw_blobs', return_value={b: second}) as raw:
            fetch.side_effect = lambda key, *args, local_only=False: None if local_only else first
            expected = {'proofs/first.lean', 'proofs/second.lean'}
            for _ in range(2):
                self.assertEqual(pipeline.settled_roots(tree, Path(tmp), revision='rev'), expected)
            raw.assert_called_once_with('rev', tree, partial=True)
            native.assert_called_once()
            self.assertEqual([c.args for c in fetch.call_args_list if not c.kwargs.get('local_only')], [(a,)])

    def test_review_rest_fallback_pins_hash_and_reuses_only_verified_bytes(self):
        raw = b'{"known":{"landed":{}}}'
        sha = pipeline.on_main.blob_id(raw)
        tree = {'content/open_review.json': sha}
        expected = {'proofs/landed.lean'}
        with TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'fetch_blob') as fetch, \
                patch.object(pipeline.on_main, 'native_blobs', return_value=None), \
                patch.object(pipeline.on_main, 'pinned_raw_blobs', return_value=None), \
                patch('builtins.print') as log:
            directory = Path(tmp)
            fetch.side_effect = lambda key, *args, local_only=False: None if local_only else raw
            self.assertEqual(pipeline.settled_roots(tree, directory, revision='rev'), expected)
            self.assertEqual(fetch.call_args.args, (sha,))
            fetch.reset_mock()
            self.assertEqual(pipeline.settled_roots(tree, directory), expected)
            fetch.assert_called_once_with(sha, pipeline.REPO, local_only=True)
            log.assert_not_called()
            (directory / '.oma/review-cache' / sha).write_bytes(b'{"known":{"wrong":{}}}')
            self.assertEqual(pipeline.settled_roots(tree, directory), set())
            log.assert_called_once_with('Incomplete local review data. Check upstream manually:',
                                        'content/open_review.json')

    def test_review_rest_budget_includes_malformed_and_mismatched_replies(self):
        paths = [f'data/settled_elsewhere/{i}.json' for i in range(3)]
        tree = {path: pipeline.on_main.blob_id(path.encode()) for path in paths}
        calls = []

        def read(sha, *args, local_only=False):
            if local_only:
                return None
            calls.append(sha)
            if len(calls) == 1:
                raise ValueError('bad base64')
            return b'{"entries":{"wrong":{}}}'

        with TemporaryDirectory() as tmp, patch.object(pipeline.on_main, 'fetch_blob', side_effect=read), \
                patch.object(pipeline.on_main, 'native_blobs', return_value=None), \
                patch.object(pipeline.on_main, 'pinned_raw_blobs', return_value=None), \
                patch('builtins.print') as log:
            self.assertEqual(pipeline.settled_roots(tree, Path(tmp), revision='rev'), set())
            self.assertEqual(calls, list(tree.values())[:2])
            log.assert_called_once_with('Incomplete local review data. Check upstream manually:', *paths)

    def test_archive_arxiv_ids_keep_leaf_and_reduction_scope(self):
        text = ('- **arXiv 2609.17321, arXiv 2302.10044.** See arXiv 2101.12345.\n'
                '| [arxiv-1201.1234](url) | related arXiv 2202.12345 |\n'
                '| arXiv 2002.12874 R1.H1, A237260 R1.H1 | batch |\n'
                '| arxiv-2310.12345.R1.H2.R2.H3 | nested |\n'
                '| arXiv 2401.12345 R1 | reduction only |\n'
                '| arXiv 2401.123456 | malformed |')
        self.assertEqual(pipeline.excluded(text), {
            'proofs/arxiv-2609.17321.lean', 'proofs/arxiv-2302.10044.lean',
            'proofs/arxiv-1201.1234.lean', 'proofs/arxiv-2002.12874.R1.H1.lean',
            'proofs/oeis-a237260.R1.H1.lean', 'proofs/arxiv-2310.12345.R1.H2.R2.H3.lean',
        })

    def test_archive_mse_and_catalog_leaves_preserve_exact_scope(self):
        text = ('| MSE 3219050 R1.H3.R2.H2 | see MSE 3219051 |\n'
                '| MSE 3286093 R2 | reduction only |\n'
                '| A000001.R1.H2.R1.H2 | nested OEIS |\n'
                '| [mse-5153990](url) | reason |\n'
                '| [Erdos340.erdos_340.variants._33_mem_sub.R2.H2](url) | reason |\n'
                '| MinimalPrime.base_seventeen R1.H2.R1.H2 | reason |\n'
                '| MinimalPrime.base_seventeen.R1.H2.R1 | reduction only |')
        self.assertEqual(pipeline.excluded(text), {
            'proofs/oeis-a000001.R1.H2.R1.H2.lean',
            'proofs/mse-3219050.R1.H3.R2.H2.lean', 'proofs/mse-5153990.lean',
            'proofs/Erdos340.erdos_340.variants._33_mem_sub.R2.H2.lean',
            'proofs/MinimalPrime.base_seventeen.R1.H2.R1.H2.lean',
        })

    def test_grouped_archive_ids_stop_at_prose(self):
        text = ('- **A146126, A259781 and A259782 on Dec 12.** More info.\n'
                '| A383779, A383780 | compare A000001 |\n'
                '| MO 143577, MO 262444, A269904 R1.H1, A327263 | see MO 101 |\n'
                '- **A000002.** Related examples, MO 900 and A000003.\n'
                '| A000004, see also A000005, A000006 | unrelated |')
        self.assertEqual(pipeline.excluded(text), {
            'proofs/oeis-a146126.lean', 'proofs/oeis-a259781.lean', 'proofs/oeis-a259782.lean',
            'proofs/oeis-a383779.lean', 'proofs/oeis-a383780.lean',
            'proofs/mo-143577.lean', 'proofs/mo-262444.lean',
            'proofs/oeis-a269904.R1.H1.lean', 'proofs/oeis-a327263.lean',
            'proofs/oeis-a000002.lean', 'proofs/oeis-a000004.lean',
        })

    def test_pending_descendants_defer_roots_without_hiding_them(self):
        roots = ['proofs/oeis-a327859.lean', TARGET, 'proofs/x.lean', 'proofs/y.lean']
        tracked = ['reductions/oeis-a327859.R1.H2.R2.H1.R1.lean', 'proofs/x.R2.H1.lean']
        self.assertEqual(pipeline.fresh_roots_first(roots, tracked),
                         [TARGET, 'proofs/y.lean', roots[0], 'proofs/x.lean'])
        self.assertEqual(pipeline.fresh_roots_first(roots, []), roots)

    def test_unreduced_checks_all_reduction_numbers_before_pagination(self):
        tree = {'statements/new.lean', 'statements/older.lean', 'statements/old.lean',
                'reductions/new.R12.lean', 'reductions/older.R1.lean',
                'statements/done.lean', 'proofs/done.lean', 'statements/settled.lean'}
        args = (tree, {'statements/new.lean': 1}, [], set(), {'proofs/settled.lean'})
        self.assertEqual(pipeline.rank(*args)[0],
                         ['proofs/new.lean', 'proofs/old.lean', 'proofs/older.lean'])
        self.assertEqual(pipeline.rank(*args, unreduced=True)[0], ['proofs/old.lean'])

    def test_recent_roots_and_uncovered_last_steps_only(self):
        tree = {'statements/new.lean', 'statements/mo-101.lean', 'statements/mo-102.lean',
                'statements/x.lean', 'proofs/x.lean', 'reductions/x.R1.lean', 'reductions/y.R1.lean'}
        leaves = [(f'proofs/{n}.R1.H1.lean', f'reductions/{n}.R1.lean', True, 42) for n in 'xyz']
        skip = pipeline.excluded('| MO 102 | see MO 101 |\n| A000007 R1.H2 | blocked |')
        self.assertIn('proofs/oeis-a000007.R1.H2.lean', skip)
        roots, closures = pipeline.rank(tree, {'statements/new.lean': 1}, leaves, skip)
        self.assertEqual(roots, ['proofs/new.lean', TARGET])
        self.assertEqual(closures, ['proofs/y.R1.H1.lean'])

    def test_claimed_and_multiple_leaves_do_not_count(self):
        with TemporaryDirectory() as tmp:
            leaf = {'node': 'p.R1.H1', 'file': 'reductions/p.R1.lean'}
            items = [{'problemId': key, 'openNeeded': 1, 'leaves': leaves}
                     for key, leaves in [('a', [leaf, leaf]), ('b', [{**leaf, 'claim': 'other'}]), ('p', [leaf])]]
            (Path(tmp) / 'one-open.json').write_text(json.dumps({'leads': {'items': items}}))
            self.assertEqual(len(list(pipeline.one_open(Path(tmp)))), 1)

    def test_queue_is_bounded_and_stops_on_failure(self):
        paths = ['proofs/' + 'a' * 100 + str(i) + '.lean' for i in range(500)]
        groups = list(pipeline.chunks(paths + paths))
        self.assertEqual([path for group in groups for path in group], paths)
        self.assertTrue(all(len(g) <= 200 and len(quote(','.join(g), safe='')) <= 7400 for g in groups))
        with patch.object(status, 'site_receipts', return_value=None) as fetch:
            self.assertEqual(pipeline.queue(paths), {})
            fetch.assert_called_once()

    def test_only_exact_receipt_poll_for_linked_pr_defers(self):
        row = ('## Waiting on the platform\n| [MO 101](proofs/mo-101.lean) | [Site receipt 99](x) '
               '[#8](https://github.com/x/y/pull/8) | Next check via site receipts. '
               'Next check at 1970-01-01 00:01 UTC. |\n')
        with TemporaryDirectory() as tmp, patch.object(status, 'ROOT', Path(tmp)):
            cache = Path(tmp) / '.oma/pipeline-polls.json'
            cache.parent.mkdir()
            cache.write_text(json.dumps({TARGET: ['99', 900]}))
            self.assertFalse(status.waiting_checks(row, NOW)[0]['due'])
            for changed in [row.replace('99', '98'), row.replace('pull/', ''),
                            row.replace('site receipts', 'GitHub')]:
                self.assertTrue(status.waiting_checks(changed, NOW)[0]['due'])
            self.assertTrue(status.waiting_checks(row, NOW + dt.timedelta(hours=2))[0]['due'])
