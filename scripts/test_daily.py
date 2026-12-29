"""Offline regression tests for the active proof workflow."""
import datetime as dt
import json
import unittest
from argparse import Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import discovery
import filing
import inventory
import on_main
import pace
import pipeline
import status

TARGET = 'proofs/mo-101.lean'
BEGIN = {'op': 'start', 'stage': 'fast', 'lane': 'root', 'target': TARGET, 'at': 100}
NOW = dt.datetime.fromtimestamp(10000, dt.timezone.utc)


class Timer(unittest.TestCase):
    def test_extension_preserves_halfway_and_elapsed_through_interruption(self):
        args = Namespace(op='extend', minutes=10, note='two intervals', evidence='four minutes each')
        events = [BEGIN, *pace.record(args, [BEGIN], 900)]
        self.assertEqual(events[-1]['target'], TARGET)
        self.assertIn('HALF-TIME', pace.warning(pace.current(events, 1000)))
        events += [{'op': 'half', 'note': 'two intervals', 'at': 1000},
                   {'op': 'stop', 'target': TARGET, 'state': 'interrupted', 'at': 1200},
                   {**BEGIN, 'stage': 'ordinary', 'at': 1500}]
        job = pace.current(events, 2799)
        self.assertEqual((job['elapsed'], job['stage'], job['extra']), (2399, 'fast', 10))
        self.assertEqual(pace.warning(job), '')
        self.assertIn('40 active minutes', pace.warning(pace.current(events, 2800)))
        self.assertEqual(pace.totals(events, 0, 2800)[0]['root'], 2400)

    def test_extension_requires_an_unexpired_proof_and_evidence(self):
        args = Namespace(op='extend', minutes=10, note='two intervals', evidence='four minutes each')
        for events, now in [([], 100), ([{**BEGIN, 'stage': 'screen'}], 101), ([BEGIN], 1900)]:
            with self.assertRaises(ValueError):
                pace.record(args, events, now)
        for change in [{'minutes': 0}, {'minutes': -1}, {'evidence': ' '}, {'note': ''}]:
            with self.assertRaises(ValueError):
                pace.record(Namespace(**{**vars(args), **change}), [BEGIN], 200)

    def test_extension_belongs_only_to_the_original_proof(self):
        args = Namespace(op='extend', minutes=10, note='two intervals', evidence='four minutes each')
        events = [BEGIN, *pace.record(args, [BEGIN], 120),
                  {'op': 'stop', 'target': TARGET, 'state': 'parked', 'at': 130}]
        for other in [{'target': 'proofs/mo-102.lean'}, {'new_idea': 'explicit witness'}]:
            job = pace.current([*events, {**BEGIN, **other, 'at': 200}], 210)
            self.assertEqual((job['extra'], job['elapsed']), (0, 10))

    def test_interrupted_job_preserves_budget_and_stage(self):
        events = [BEGIN, {'op': 'stop', 'target': TARGET, 'at': 1700, 'state': 'interrupted'}]
        self.assertNotIn(TARGET, pace.exclusions(events, 2200))
        job = pace.current([*events, {**BEGIN, 'at': 2500, 'stage': 'ordinary'}], 2700)
        self.assertEqual(job['elapsed'], 1800)
        self.assertIn('TIME BOX OVER', pace.warning(job))

    def test_pick_skips_unknown_tried_and_stale(self):
        cache = {'commit': 'abc', 'observed': 99, 'leads': [
            {'lane': 'root', 'screen': 'unknown', 'path': 'proofs/unknown.lean'},
            {'lane': 'root', 'screen': 'screen', 'path': TARGET}]}
        self.assertEqual(pace.pick(cache, [], 100, 'root').target, TARGET)
        with self.assertRaises(ValueError):
            pace.pick(cache, [], 1100, 'root')
        with self.assertRaises(ValueError):
            pace.pick(cache, [BEGIN], 200, 'root')

    def test_exclusion_expires(self):
        events = [BEGIN, {'op': 'stop', 'target': TARGET, 'at': 200, 'until': 1000, 'state': 'deferred'}]
        self.assertIn(TARGET, pace.exclusions(events, 999))
        self.assertNotIn(TARGET, pace.exclusions(events, 1000))

    def test_decision_and_reopening(self):
        args = Namespace(op='half', decision='yes', note='bound', route=None)
        with self.assertRaises(ValueError):
            pace.record(args, [BEGIN], 1000)
        args.decision = 'no'
        events = [BEGIN, *pace.record(args, [BEGIN], 1000)]
        self.assertIn(TARGET, pace.exclusions(events, 2000))
        start = Namespace(**BEGIN, note='', new_idea=None)
        with self.assertRaises(ValueError):
            pace.record(start, events, 2000)
        start.new_idea = 'explicit witness'
        events.extend(pace.record(start, events, 2000))
        self.assertEqual(pace.current(events, 2002)['elapsed'], 2)

    def test_review_ignores_pauses_and_restarts_after_review(self):
        events = [BEGIN, {'op': 'pause', 'at': 110}, {'op': 'resume', 'at': 4000}]
        self.assertFalse(pace.review_due(events, 90389))
        self.assertTrue(pace.review_due(events, 90390))
        self.assertEqual(pace.active_start(events, 90390), 100)
        self.assertFalse(pace.review_due([*events, {'op': 'review', 'at': 90390}], 90391))

    def test_authoritative_times_and_merge_type(self):
        text = f'- `{TARGET}` #7, 2026-01-03 02:00 UTC, receipt 11'
        confirmed = {'7': {'createdAt': '2026-01-03T01:00:12Z', 'mergedAt': '2026-01-03T01:05:10Z'}}
        filed, merged = pace.with_singles([], text, confirmed)
        self.assertEqual(merged['kind'], 'merged-root')
        self.assertEqual(merged['at'] - filed['at'], 298)


class Leads(unittest.TestCase):
    def test_first_scan_rivals_and_batch_ancestor(self):
        for n in ('107489', '108076', '115639'):
            path = f'proofs/mo-{n}.lean'
            result = discovery.classify(path, {path: 'no pending receipt'}, {path: 7}, {})
            self.assertTrue(result.startswith('PR #7'))
        child = 'proofs/mo-101.R1.H1.lean'
        self.assertIn('PR #2', discovery.classify(child, {}, {}, {TARGET: 2}))
        self.assertEqual(discovery.classify(child, {}, {}, {}), 'unknown')
        self.assertIn('pending statement', discovery.classify(child, {}, {}, {'statements/mo-101.lean': 42}))
        self.assertEqual(discovery.classify(TARGET, {TARGET: 'no pending receipt'}, {TARGET: None}, None), 'unknown')

    def test_pending_reduction_blocks_clear_proof(self):
        target = 'proofs/oeis-a322099.lean'
        reduction = 'reductions/oeis-a322099.R1.lean'
        receipts = {target: 'no pending receipt'}
        prs = {target: None, reduction: None}
        self.assertEqual(discovery.classify(target, receipts, prs, {}), 'unknown')
        receipts[reduction] = '#84095 @dzako'
        self.assertIn('#84095', discovery.classify(target, receipts, prs, {}))
        self.assertIn('PR #7', discovery.classify(target, {}, {reduction: 7}, {}))

    def test_only_direct_unmerged_reductions_and_dotted_root(self):
        node = 'Example.Rat.rank.R1.H2'
        target = f'proofs/{node}.lean'
        first, second, third = [f'reductions/{node}.R{i}.lean' for i in range(1, 4)]
        recent = {first: 1, third: 3, f'reductions/{node}.R3.H1.R1.lean': 4}
        paths = discovery.competition_paths(target, {first}, recent)
        self.assertEqual(paths, [target, 'proofs/Example.Rat.rank.lean', second, third])
        self.assertIn('PR #3', discovery.classify(target, {}, {}, recent, paths))
        self.assertIn('pending statement', discovery.classify(
            target, {}, {}, {'statements/Example.Rat.rank.lean': 8}))

    def test_named_search_groups_children_and_uses_actual_batch_paths(self):
        leaf = 'proofs/mo-101.R1.H2.lean'
        other = 'proofs/Example.Rat.rank.R1.H2.lean'
        files = {'totalCount': 2, 'pageInfo': {'hasNextPage': False},
                 'nodes': [{'path': TARGET}, {'path': 'proofs/unrelated.lean'}]}
        pr = dict(number=7, state='OPEN', files=files)
        result = {'data': {'r0': {'issueCount': 1, 'nodes': [pr], 'pageInfo': {'hasNextPage': False}},
                           'r1': {'issueCount': 1, 'nodes': [pr], 'pageInfo': {'hasNextPage': False}}}}
        with patch.object(on_main, 'gh_json', return_value=result) as api:
            found, complete = discovery.search_files([TARGET, leaf, other])
            query = api.call_args.kwargs['fields'][1]
            self.assertEqual(query.count('mo-101'), 1)
            self.assertIn('Example.Rat.rank', query)
            self.assertEqual(complete, {leaf, TARGET, other})
            self.assertEqual(found, {TARGET: 7, 'proofs/unrelated.lean': 7})
            self.assertIn('PR #7', discovery.classify(leaf, {}, {}, found))
            self.assertIsNone(discovery.competition_reason(
                other, {}, {}, found, discovery.competition_paths(other, {}, found)))

    def test_search_transport_retry_preserves_other_roots(self):
        empty = {'data': {'r0': {'issueCount': 0, 'nodes': [], 'pageInfo': {'hasNextPage': False}}}}
        with patch.object(on_main, 'gh_json', side_effect=[None, None, empty, None]) as api:
            self.assertEqual(discovery.search_files([TARGET, 'proofs/mo-102.lean']),
                             ({}, {'proofs/mo-102.lean'}))
            self.assertEqual(api.call_count, 4)
            self.assertIn("search/issues?", api.call_args.args[0])
        with (patch.object(on_main, 'gh_json', return_value=None) as api,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 1, 46])):
            self.assertEqual(discovery.search_files([TARGET, 'proofs/mo-102.lean']), ({}, set()))
            self.assertEqual(api.call_count, 1)

    def test_rest_search_recovers_actual_batch_files_after_gateway_failure(self):
        leaf = 'proofs/mo-101.R1.H2.lean'
        item = dict(number=7, state='open', pull_request={'url': 'pr'})
        page = dict(items=[item], total_count=1, incomplete_results=False)
        files = dict(totalCount=2, nodes=[dict(path=leaf), dict(path=TARGET)],
                     pageInfo=dict(hasNextPage=False))
        pr = dict(number=7, state='OPEN', headRefOid='head', baseRefOid='base', files=files)

        def direct(row):
            return {'data': {'repository': {'pullRequest': row}}}

        with patch.object(on_main, 'gh_json', side_effect=[None, page, direct(pr)]) as api:
            self.assertEqual(discovery.search_files([TARGET, leaf]),
                             ({TARGET: 7, leaf: 7}, {TARGET, leaf}))
            self.assertIn('mo-101', api.call_args_list[1].args[0])
            self.assertIn('pullRequest(number:7)', api.call_args.kwargs['fields'][1])
            self.assertIn('files(first:5)', api.call_args.kwargs['fields'][1])
        reduction = 'reductions/mo-101.R1.H2.R3.lean'
        targets = [TARGET, leaf, reduction, 'reductions/mo-101.R1.lean']
        batch = dict(pr, files=dict(files, nodes=[dict(path=reduction), dict(path=leaf)]))
        with patch.object(on_main, 'gh_json', side_effect=[
                {'errors': [{'message': 'Bad Gateway'}]}, page, direct(batch)]) as api:
            self.assertEqual(discovery.search_files(targets),
                             ({reduction: 7, leaf: 7}, set(targets)))
            self.assertEqual(api.call_args_list[0].kwargs['fields'][1].count('mo-101'), 1)
        two = dict(page, items=[item, dict(item, number=8)], total_count=2)
        with patch.object(on_main, 'gh_json', side_effect=[None, two, direct(pr), None]):
            self.assertEqual(discovery.search_files([TARGET]), ({TARGET: 7, leaf: 7}, set()))
        for bad in (dict(page, incomplete_results=True), dict(page, total_count=2),
                    dict(page, items=[dict(item, state='closed')])):
            with patch.object(on_main, 'gh_json', side_effect=[None, bad]):
                self.assertEqual(discovery.search_files([TARGET]), ({}, set()))
        for bad in (None, dict(direct(pr), errors=['partial']), direct(dict(pr, number=8)),
                    direct(dict(pr, state='CLOSED')), direct(dict(pr, files=dict(files, totalCount=3)))):
            with patch.object(on_main, 'gh_json', side_effect=[None, page, bad]):
                self.assertEqual(discovery.search_files([TARGET]), ({}, set()))

    def test_rest_search_empty_and_deadline(self):
        empty = dict(items=[], total_count=0, incomplete_results=False)
        with patch.object(on_main, 'gh_json', side_effect=[None, empty]):
            self.assertEqual(discovery.search_files([TARGET]), ({}, {TARGET}))
        with (patch.object(on_main, 'gh_json', return_value=None) as api,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 1, 46])):
            self.assertEqual(discovery.search_files([TARGET]), ({}, set()))
            self.assertEqual(api.call_count, 1)

    def test_named_search_incomplete_results_never_clear(self):
        files = {'totalCount': 1, 'pageInfo': {'hasNextPage': False}, 'nodes': [{'path': TARGET}]}
        pr = dict(number=7, state='OPEN', files=files)
        for data in (None, {'errors': ['partial']}, {'data': {}},
                     {'data': {'r0': {'issueCount': 2, 'nodes': [pr]}}},
                     {'data': {'r0': {'issueCount': 2, 'nodes': [pr, pr]}}},
                     {'data': {'r0': {'issueCount': 1, 'nodes': [dict(pr, state='CLOSED')]}}}):
            with patch.object(on_main, 'gh_json', return_value=data):
                self.assertFalse(discovery.search_files([TARGET])[1])

    def test_named_search_checks_later_pages_before_clearing(self):
        def page(numbers, cursor=None, total=6):
            def row(n):
                files = {'totalCount': 1, 'pageInfo': {'hasNextPage': False},
                         'nodes': [{'path': TARGET if n == 6 else f'proofs/{n}.lean'}]}
                return dict(number=n, state='OPEN', files=files)
            info = {'hasNextPage': cursor is not None, 'endCursor': cursor}
            return {'data': {'r0': {'issueCount': total, 'pageInfo': info,
                                    'nodes': [row(n) for n in numbers]}}}

        first = page(range(1, 6), 'page2')
        with patch.object(on_main, 'gh_json', side_effect=[first, page([6])]) as api:
            found, complete = discovery.search_files([TARGET])
            self.assertIn('after:"page2"', api.call_args.kwargs['fields'][1])
            self.assertEqual(found[TARGET], 6)
            self.assertEqual(complete, {TARGET})
        for last in (None, page([5]), page([6], total=7), page([]), page([6], 'more')):
            with patch.object(on_main, 'gh_json', side_effect=[first, last]):
                found, complete = discovery.search_files([TARGET])
                self.assertFalse(complete)
                self.assertEqual(found['proofs/1.lean'], 1)
        with patch.object(on_main, 'gh_json', side_effect=[
                page([1], 'repeat'), page([2], 'repeat')]) as api:
            self.assertFalse(discovery.search_files([TARGET])[1])
            self.assertEqual(api.call_count, 2)
        with (patch.object(on_main, 'gh_json', return_value=first) as api,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 1, 46])):
            self.assertFalse(discovery.search_files([TARGET])[1])
            self.assertEqual(api.call_count, 1)

    def test_older_pr_replaces_lead_and_unchecked_becomes_unknown(self):
        paths = [TARGET, 'proofs/mo-102.lean', 'proofs/mo-103.lean']
        args = Namespace(live=True, pages=1, offset=0, limit=3, search_prs=True)
        statements = dict.fromkeys(paths, '∃ n : ℕ, n < 8')
        with (TemporaryDirectory() as tmp, patch.object(pipeline, 'CACHE', Path(tmp) / 'cache'),
              patch.object(discovery.batch_map, 'load', return_value={}),
              patch.object(discovery, 'recent_files', return_value={}),
              patch.object(discovery, 'proof_index', return_value={}),
              patch.object(discovery, 'sources', return_value=statements),
              patch.object(discovery, 'pending', side_effect=lambda chunk, *_: dict.fromkeys(chunk)),
              patch.object(discovery, 'search_files', return_value=(
                  {'reductions/mo-101.R3.lean': 99}, {paths[1]})),
              patch.object(pipeline, 'queue', side_effect=lambda chunk: dict.fromkeys(chunk, 'no pending receipt'))):
            leads, blocked = pipeline.shortlist([paths, []], {}, {}, args, {}, 100)
            self.assertIn('PR #99', blocked[TARGET]['reason'])
            self.assertEqual([(r['path'], r['screen']) for r in leads],
                             [(paths[1], 'screen'), (paths[2], 'unknown')])

    def test_partial_batch_never_clears(self):
        files = {'totalCount': 3, 'pageInfo': {'hasNextPage': False}, 'nodes': [{'path': TARGET}]}
        result = {'data': {'repository': {'pullRequests': {'nodes': [{'number': 4, 'files': files}]}}}}
        result['data']['repository']['pullRequests']['pageInfo'] = {'hasNextPage': False}
        with patch.object(on_main, 'gh_json', return_value=result):
            self.assertIsNone(discovery.recent_files())
            files['totalCount'] = 1
            self.assertEqual(discovery.recent_files(), {TARGET: 4})

    def test_batch_continuation_checks_refs_and_coverage(self):
        def files(start, end):
            return {'totalCount': 106, 'nodes': [{'path': f'{i}.lean'} for i in range(start, end)],
                    'pageInfo': {'hasNextPage': end < 106, 'endCursor': f'file{end}'}}

        row = dict(number=4, headRefOid='head', baseRefOid='base', files=files(0, 5))
        first = {'data': {'repository': {'pullRequests': {
            'nodes': [row], 'pageInfo': {'hasNextPage': False}}}}}

        def reply(batch, **changes):
            pr = dict(row, state='OPEN', files=batch)
            pr.update(changes)
            return {'data': {'repository': {'pullRequest': pr}}}

        middle = reply(files(5, 105))
        last = files(105, 106)
        with patch.object(on_main, 'gh_json', side_effect=[first, middle, reply(last)]) as read:
            self.assertEqual(discovery.recent_files(), {f'{i}.lean': 4 for i in range(106)})
            self.assertIn('after:"file105"', read.call_args_list[-1].kwargs['fields'][1])
        for bad in (None, {'errors': ['timeout']}, reply(last, headRefOid='new'),
                    reply(last, baseRefOid='new'), reply(last, state='CLOSED'),
                    reply(dict(last, totalCount=107)), reply(dict(last, nodes=[{'path': '2.lean'}])),
                    reply(dict(last, nodes=[]))):
            with patch.object(on_main, 'gh_json', side_effect=[first, middle, bad]):
                self.assertIsNone(discovery.recent_files())
        with (patch.object(on_main, 'gh_json', side_effect=[first]) as read,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 46])):
            self.assertIsNone(discovery.recent_files())
            self.assertEqual(read.call_count, 1)

    def test_recent_direct_lookup_after_both_connection_reads_fail(self):
        sample = [dict(number=n, state='open', head={'sha': str(n)}, base={'sha': 'base'})
                  for n in range(1, 41)]

        def group(start):
            return {'data': {'repository': {
                f'p{n}': dict(number=n, state='OPEN', headRefOid=str(n), baseRefOid='base',
                              files={'totalCount': 1, 'pageInfo': {'hasNextPage': False},
                                     'nodes': [{'path': f'{n}.lean'}]})
                for n in range(start, start+5)}}}

        replies = [None, None, sample, *(group(n) for n in range(1, 41, 5))]
        with patch.object(on_main, 'gh_json', side_effect=replies) as read:
            self.assertEqual(discovery.recent_files(), {f'{i}.lean': i for i in range(1, 41)})
            self.assertEqual([call.kwargs['timeout'] for call in read.call_args_list[:2]], [15, 5])
            self.assertIn('per_page=40', read.call_args_list[2].args[0])
            self.assertIn('p40:pullRequest(number:40)', read.call_args_list[-1].kwargs['fields'][1])
        split = [*replies[:3], None, group(1), group(1), *replies[4:]]
        with patch.object(on_main, 'gh_json', side_effect=split) as read:
            self.assertEqual(discovery.recent_files(), {f'{i}.lean': i for i in range(1, 41)})
            queries = [call.kwargs['fields'][1] for call in read.call_args_list[4:6]]
            self.assertEqual([q.count(':pullRequest(') for q in queries], [2, 3])
            self.assertIn('p3:pullRequest(', queries[1])
        # A failed split gets at most one REST subgroup. Verify the pinned
        # revisions after reading the filenames, including multi-file PRs.
        first = dict(sample[0], changed_files=2)
        second = dict(sample[1], changed_files=1)
        files = [{'filename': '1.lean'}, {'filename': TARGET}]
        failed = [*replies[:3], None, None]
        recovered = [*failed, files, first, [{'filename': '2.lean'}], second]
        with patch.object(on_main, 'gh_json', side_effect=[*recovered, group(1), *replies[4:]]) as read:
            self.assertEqual(discovery.recent_files(),
                             {**{f'{i}.lean': i for i in range(1, 41)}, TARGET: 1})
            self.assertTrue(read.call_args_list[5].args[0].endswith('/1/files?per_page=100'))
            self.assertTrue(read.call_args_list[6].args[0].endswith('/pulls/1'))
        for change in (dict(number=2), dict(state='closed'), dict(head={'sha': 'new'}),
                       dict(base={'sha': 'new'}), dict(changed_files=101), dict(changed_files=1)):
            with patch.object(on_main, 'gh_json', side_effect=[*failed, files, dict(first, **change)]):
                self.assertIsNone(discovery.recent_files())
        for bad in (None, [], files[:1]*2, [{}], [{'filename': ''}], [{'filename': 5}]):
            with patch.object(on_main, 'gh_json', side_effect=[*failed, bad]):
                self.assertIsNone(discovery.recent_files())
        with patch.object(on_main, 'gh_json', side_effect=[*recovered, None]):
            self.assertIsNone(discovery.recent_files())
        with (patch.object(on_main, 'gh_json', side_effect=[*failed, files]) as read,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 1, 2, 43, 44, 46])):
            self.assertIsNone(discovery.recent_files())
            self.assertEqual(read.call_args_list[-1].kwargs['timeout'], 1)
        for failure in ([None, None, None], [{'errors': ['partial']}]):
            with patch.object(on_main, 'gh_json', side_effect=[*replies[:3], *failure]):
                self.assertIsNone(discovery.recent_files())
        for bad in (None, sample[1:], sample[:-1] + sample[:1]):
            with patch.object(on_main, 'gh_json', side_effect=[None, None, bad]):
                self.assertIsNone(discovery.recent_files())
        for change in (dict(state='CLOSED'), dict(number=3), dict(headRefOid='new'),
                       dict(baseRefOid='new'), dict(files=None)):
            last = group(36)
            last['data']['repository']['p40'].update(change)
            with patch.object(on_main, 'gh_json', side_effect=[*replies[:-1], last]):
                self.assertIsNone(discovery.recent_files())
        with (patch.object(on_main, 'gh_json', side_effect=replies) as read,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 1, 2, 46])):
            self.assertIsNone(discovery.recent_files())
            self.assertEqual(read.call_count, 4)

    def test_recent_transport_fallback_checks_all_pages(self):
        def page(start):
            rows = [{'number': n, 'files': {'totalCount': 1, 'pageInfo': {'hasNextPage': False},
                                              'nodes': [{'path': f'{n}.lean'}]}}
                    for n in range(start, start+5)]
            info = {'hasNextPage': True, 'endCursor': f'cursor{start}'}
            return {'data': {'repository': {'pullRequests': {'nodes': rows, 'pageInfo': info}}}}

        pages = [page(n) for n in range(40, 0, -5)]
        with patch.object(on_main, 'gh_json', side_effect=[None, *pages]) as read:
            self.assertEqual(discovery.recent_files(), {f'{n}.lean': n for n in range(5, 45)})
            self.assertEqual(read.call_count, 9)
            self.assertIn('first:5,after:"cursor40"', read.call_args_list[2].kwargs['fields'][1])
        partial = page(30)
        partial['data']['repository']['pullRequests']['nodes'][0]['files']['totalCount'] = 2
        for bad in (None, partial, page(40), {'errors': ['unavailable']}):
            with patch.object(on_main, 'gh_json', side_effect=[None, page(40), bad]):
                self.assertIsNone(discovery.recent_files())

        with (patch.object(on_main, 'gh_json', side_effect=[None, page(40)]) as read,
              patch.object(discovery.time, 'monotonic', side_effect=[0, 46])):
            self.assertIsNone(discovery.recent_files())
            self.assertEqual(read.call_count, 2)

    def test_pagination_refills_after_unavailable_leads(self):
        paths = [f'proofs/mo-{i}.lean' for i in range(31)]
        args = Namespace(live=True, pages=2, offset=0, limit=1)
        with (TemporaryDirectory() as tmp, patch.object(pipeline, 'CACHE', Path(tmp) / 'cache'),
              patch.object(discovery, 'recent_files', return_value={}),
              patch.object(discovery, 'proof_index', return_value={}),
              patch.object(discovery, 'sources', return_value={paths[-1]: '∃ n : ℕ, n < 8'}),
              patch.object(discovery, 'pending', side_effect=lambda chunk, *_: dict.fromkeys(
                  chunk, None if paths[-1] in chunk else 7)),
              patch.object(pipeline, 'queue', side_effect=lambda chunk: dict.fromkeys(chunk, 'no pending receipt'))):
            leads, blocked = pipeline.shortlist([paths, []], {}, {}, args, {}, 100)
            self.assertEqual(len(blocked), 30)
            self.assertEqual(leads[0]['path'], paths[-1])

    def test_difficult_first_page_does_not_displace_a_simple_witness(self):
        paths = [f'proofs/mo-{i}.lean' for i in range(31)]
        args = Namespace(live=True, pages=2, offset=0, limit=1)
        statements = dict.fromkeys(paths, 'Tendsto f atTop (nhds 0)')
        statements[paths[-1]] = '∃ n : ℕ, n < 8'
        with (TemporaryDirectory() as tmp, patch.object(pipeline, 'CACHE', Path(tmp) / 'cache'),
              patch.object(discovery, 'recent_files', return_value={}),
              patch.object(discovery, 'proof_index', return_value={}),
              patch.object(discovery, 'sources', return_value=statements),
              patch.object(discovery, 'pending', side_effect=lambda chunk, *_: dict.fromkeys(chunk)),
              patch.object(pipeline, 'queue', side_effect=lambda chunk: dict.fromkeys(chunk, 'no pending receipt'))):
            leads, _ = pipeline.shortlist([paths, []], {}, {}, args, {}, 100)
            self.assertEqual(leads[0]['path'], paths[-1])
            self.assertEqual(leads[0]['screen'], 'screen')

    def test_archive_formats_and_feasibility(self):
        self.assertIn(TARGET, pipeline.excluded('- **MO 101.** topic'))
        self.assertIn('proofs/oeis-a000123.R1.H2.lean', pipeline.excluded('- 2026-12-10, A000123 R1.H2.'))
        simple = discovery.assess(TARGET, 'theorem main : ∃ n : ℕ, n < 8 := by sorry', {})
        hard = discovery.assess(TARGET, 'def sample := Fin 5\ntheorem main : ∀ n : ℕ, Infinite (Set ℕ)', {})
        self.assertGreater(simple['score'], hard['score'])
        self.assertNotIn('finite', hard['signals'])


class Ledger(unittest.TestCase):
    def test_confirmed_site_delivery_stops_filing_alert_at_the_actual_receipt_time(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'proofs').mkdir()
            (root / TARGET).write_bytes(b'checked')
            (root / 'filings.json').write_text('{}')
            (root / 'SINGLES.md').write_text('')
            (root / '.oma').mkdir()
            journal = root / '.oma/pace.jsonl'
            journal.write_text(json.dumps({'op': 'result', 'kind': 'eligible', 'at': 90,
                                           'target': TARGET}) + '\n')
            (root / '.oma/site-receipts.tsv').write_text(
                f'99\tabc\t{TARGET}\ttaken\treceipt 77\n'
                f'123\tdef\t{TARGET}\ttaken\treceipt 88\n')
            cmd = ['inventory.py', 'track', TARGET, '--blob', on_main.blob_id(b'checked'),
                   '--evidence', 'Matched the live batch and hashes.', '--receipt', '88', '--platform']
            with (patch.object(inventory, 'ROOT', root), patch.object(status, 'ROOT', root),
                  patch.object(pace, 'JOURNAL', journal), patch('sys.stdout'),
                  patch.object(pace.time, 'time', return_value=2000)):
                with patch('sys.argv', cmd + ['uncertain']):
                    inventory.main()
                self.assertTrue(any('OVERDUE' in s for s in status.box_actions('', NOW)))
                with patch('sys.argv', cmd + ['site']):
                    inventory.main()
                    inventory.main()
                self.assertFalse(any('OVERDUE' in s for s in status.box_actions('', NOW)))
            events = pace.read(journal)
            filed, = [e for e in events if e.get('kind') == 'filed']
            self.assertIn('#88', filed['note'])
            self.assertEqual(filed['at'], 2000)
            self.assertEqual(pace.totals(events, 0, 3000)[3], {TARGET: 123})
            self.assertFalse(pace.totals(events, 124, 3000)[1]['filed'])

    def test_late_verification_preserves_active_time_and_earliest_filing(self):
        events = [BEGIN, {'op': 'result', 'kind': 'filed', 'at': 230, 'target': TARGET},
                  {'op': 'result', 'kind': 'filed', 'at': 300, 'filed_at': 50, 'target': TARGET},
                  {'op': 'stop', 'at': 500}]
        seconds, _, _, filed = pace.totals(events, 0, 1000)
        self.assertEqual(seconds['root'], 400)
        self.assertEqual(filed[TARGET], 50)

    def test_site_delivery_requires_a_matching_local_receipt(self):
        with TemporaryDirectory() as tmp, patch.object(inventory, 'ROOT', Path(tmp)):
            root = Path(tmp)
            (root / 'proofs').mkdir()
            (root / TARGET).write_bytes(b'checked')
            (root / '.oma').mkdir()
            records = root / '.oma/site-receipts.tsv'
            args = Namespace(path=TARGET, blob=on_main.blob_id(b'checked'), evidence='Verified live.',
                             receipt=None, competition='clear', authorization='granted',
                             platform='site', next_utc='2026-12-28 08:32', prerequisite='main')
            rows = {}
            with self.assertRaisesRegex(ValueError, 'verified live receipt'):
                inventory.track(rows, args)
            args.receipt = 88
            records.write_text(f'123\tabc\t{TARGET}\tby pull request\treceipt 88 in shadow mode\n')
            with self.assertRaisesRegex(ValueError, 'absent from local taken ledger'):
                inventory.track(rows, args)
            records.write_text(f'9999999999\tabc\t{TARGET}\ttaken\treceipt 88\n')
            with self.assertRaisesRegex(ValueError, 'invalid time'):
                inventory.track(rows, args)
            self.assertEqual(rows, {})
            records.write_text(f'123\tabc\t{TARGET}\ttaken\treceipt 88\n')
            inventory.track(rows, args)
            row = rows[TARGET]
            self.assertEqual(row['competition'], 'clear')
            self.assertEqual(row['authorization'], 'granted')
            self.assertIn('| site |', inventory.render(TARGET, row))

    def test_readers_and_separate_blockers(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ('SINGLES.md', 'PARKED.md', 'SKIPPED.md'):
                (root / name).write_text('')
            plan = root / 'PLAN.md'
            plan.write_text('<!-- filing-inventory -->\n## Waiting on the platform\n\n## Checked, not filed\n')
            row = {'stage': 'waiting', 'competition': 'clear', 'label': f'[test]({TARGET})',
                   'head': '`1234567890`', 'receipt': 88, 'refreshes': 0, 'evidence': 'checked'}
            for block in ('authorization', 'platform', 'clear'):
                (root / 'filings.json').write_text(json.dumps({TARGET: row}))
                text = inventory.plan(plan)
                self.assertEqual(filing.rows(text)[0][-1], block)
                self.assertEqual(on_main.waiting_paths(text), {TARGET: 'receipt 88'})
                row[block] = 'granted' if block == 'authorization' else 'ready'
            (root / 'SINGLES.md').write_text(f'- `{TARGET}` #7, 2026-01-03 02:00 UTC, receipt 88')
            text = inventory.plan(plan)
            self.assertEqual(filing.rows(text), [])
            self.assertEqual(on_main.waiting_pr_numbers(text), {'7'})

    def test_bad_hash_is_blocked(self):
        args = Namespace(path=TARGET, evidence='ok', blob='0000000000')
        with TemporaryDirectory() as tmp, patch.object(inventory, 'ROOT', Path(tmp)):
            (Path(tmp) / 'proofs').mkdir()
            (Path(tmp) / TARGET).write_text('changed')
            with self.assertRaisesRegex(ValueError, 'blob'):
                inventory.track({}, args)

    def test_completed_erdos_step_does_not_trigger_clock_warning(self):
        plan = '## Waiting on the platform\n| [proof](proofs/Erdos99.erdos_99.R1.H2.lean) | PR |'
        self.assertEqual(status.unboxed_actions(plan, {'erdos99': (38, True, 90)}), [])
