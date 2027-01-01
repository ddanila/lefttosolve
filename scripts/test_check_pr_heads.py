import json
import unittest
from unittest.mock import patch

import check_pr_heads as heads
from check_pr_heads import compare_fork, observations, query_for


class PRHeadTests(unittest.TestCase):
    def test_compare_single_fork_branches_without_api(self):
        records = {f'reductions/p{i}.R1.lean': {'stage': 'waiting', 'pr': i} for i in (1, 2, 3)}
        pulls = ''.join(f"{'a'*40}\trefs/pull/{i}/head\n" for i in (1, 2, 3))
        branches = ''.join(f"{sha*40}\trefs/heads/oma/p{i}.R1-single\n"
                           for i, sha in [(1, 'a'), (2, 'b')])
        with patch('check_pr_heads.bounded_read', side_effect=[pulls.encode(), branches.encode()]) as read:
            rows = list(compare_fork('owner', [1, 2, 3], records))
        self.assertEqual([row['comparison'] for row in rows], ['match', 'different', 'unknown'])
        self.assertEqual(read.call_count, 2)
        self.assertIn('https://github.com/owner/open-math-agents.git', read.call_args.args[0])
        self.assertNotIn('state', rows[0])

    def test_legacy_branch_or_multiple_candidates(self):
        records = {'proofs/p.lean': {'stage': 'waiting', 'pr': 1}}
        pull = b'a'*40 + b'\trefs/pull/1/head\n'
        fork = b'a'*40 + b'\trefs/heads/oma/p-refile\n'
        for refs, expected in [(fork, 'match'), (fork + fork.replace(b'refile', b'proof'), 'unknown')]:
            with patch('check_pr_heads.bounded_read', side_effect=[pull, refs]):
                row, = compare_fork('owner', [1], records)
                self.assertEqual(row['comparison'], expected)

    def test_unreliable_git_advertisements_do_not_match(self):
        records = {'proofs/p.lean': {'stage': 'waiting', 'pr': 1}}
        line = b'a'*40 + b'\trefs/pull/1/head\n'
        fork = b'a'*40 + b'\trefs/heads/oma/p-single\n'
        for raw in (None, line + line, line[1:], line.replace(b'head', b'merge')):
            with patch('check_pr_heads.bounded_read', side_effect=[raw, fork]):
                row, = compare_fork('owner', [1], records)
                self.assertEqual(row['comparison'], 'unknown')
        records['proofs/q.lean'] = records['proofs/p.lean']
        with patch('check_pr_heads.bounded_read', return_value=line) as read:
            row, = compare_fork('owner', [1], records)
            self.assertIsNone(row['expected_branch'])
            self.assertEqual(row['comparison'], 'unknown')
            read.assert_called_once()

    def test_partial_response_preserves_exact_head(self):
        head = 'a' * 40
        pull = {'number': 42, 'headRefOid': head, 'state': 'OPEN'}
        response = {'data': {'repository': {'pr42': pull, 'pr43': None}},
                    'errors': [{'path': ['repository', 'pr43']}]}
        first, second = observations(response, [42, 43])
        self.assertEqual((first['head'], first['state']), (head, 'OPEN'))
        self.assertEqual(second, {'number': 43, 'available': False})

        pull['headRefOid'] = None
        first, = observations(response, [42])
        self.assertFalse(first['available'])

    def test_query_is_limited_to_explicit_numbers(self):
        query = query_for([42, 43])
        self.assertIn('pr42: pullRequest(number: 42)', query)
        self.assertIn('pr43: pullRequest(number: 43)', query)
        self.assertEqual(query.count('pullRequest('), 2)

    def test_exact_proof_is_counted_only_when_the_head_and_blob_match(self):
        from on_main import blob_id

        proof = 'proofs/mo-484262.lean'
        content = ' theorem x := trivial -- comment\n'
        oid = blob_id(content.encode())
        head = 'a' * 40
        entry = {'oid': oid, 'object': {'oid': oid, 'text': content,
                                       'isBinary': False, 'isTruncated': False}}
        target = {'oid': head, 'file': entry}
        pull = {'number': 42, 'headRefOid': head, 'state': 'OPEN',
                'headRef': {'target': target}}
        response = {'data': {'repository': {'pr42': pull}}}
        first, = observations(response, [42], proof)
        self.assertEqual(first['proof_blob'], oid)
        self.assertEqual(first['proof_length_estimate'], len('theoremx:=trivial'))

        entry['object']['text'] += 'altered'
        first, = observations(response, [42], proof)
        self.assertEqual(first['proof_status'], 'unavailable')
        target['file'] = None
        first, = observations(response, [42], proof)
        self.assertEqual(first['proof_status'], 'absent')
        target['oid'] = 'b' * 40
        first, = observations(response, [42], proof)
        self.assertTrue(first['available'])
        self.assertEqual(first['proof_status'], 'unavailable')

    def test_a_graphql_error_does_not_prove_a_path_absent(self):
        head = 'a' * 40
        pull = {'number': 42, 'headRefOid': head, 'state': 'OPEN',
                'headRef': {'target': {'oid': head, 'file': None}}}
        response = {'data': {'repository': {'pr42': pull}},
                    'errors': [{'path': ['repository', 'pr42', 'headRef', 'target', 'file']}]}
        first, = observations(response, [42], 'proofs/mo-484262.lean')
        self.assertEqual(first['proof_status'], 'unavailable')

    def test_query_fetches_only_the_named_proof(self):
        query = query_for([42, 43], 'proofs/mo-484262.lean')
        self.assertEqual(query.count('file(path: "proofs/mo-484262.lean")'), 2)
        self.assertIn('isTruncated', query)

    def test_parent_selection_uses_exact_paths_and_keeps_deferred_siblings(self):
        from inventory import pending_parents
        rows = {'p2': dict(stage='waiting', pr=20), 'p1': dict(stage='waiting', pr=10),
                'unfiled': dict(stage='waiting', pr=None)}
        for path, target in [('b', 'p2'), ('a', 'p2'), ('c', 'p1'), ('d', 'unfiled'),
                             ('e', 'p1.other'), ('f', 'c'), ('g', 'p1'), ('h', 'p1')]:
            rows[path] = dict(stage='checked', prerequisite=target, competition='unknown',
                              platform='deferred', next_utc='2030-01-01 10:00')
        rows['g']['competition'] = 'covered'
        rows['h']['competition'] = 'rival'
        result = pending_parents(rows)
        self.assertEqual(list(result), [10, 20])
        self.assertEqual(result, {10: ['c'], 20: ['a', 'b']})

    def test_external_batch_parent_is_observed_but_never_compared_to_our_fork(self):
        from inventory import pending_parents, validate_parent
        rows = {}
        for name in ('a', 'b'):
            path = f'proofs/{name}.R1.H2.lean'
            rows[path] = dict(stage='checked', competition='unknown', parent_pr=71,
                              prerequisite=f'reductions/{name}.R1.lean')
            validate_parent(path, rows[path])
        self.assertEqual(pending_parents(rows), {71: sorted(rows)})
        self.assertEqual(pending_parents(rows, include_external=False), {})
        with self.assertRaises(ValueError):
            validate_parent('proofs/other.R1.H2.lean', rows[path])
        with self.assertRaises(ValueError):
            validate_parent(path, dict(rows[path], parent_pr=-1))
        rows['reductions/b.R1.lean'] = dict(stage='waiting', pr=99)
        self.assertEqual(pending_parents(rows)[99], [path])

    def test_second_page_queries_only_remaining_parents(self):
        import check_pr_heads as heads
        from io import StringIO
        with (patch('sys.argv', ['check_pr_heads.py', '--parents', '--parent-page', '2']),
              patch.object(heads.inventory, 'parent_queue', return_value={i: [] for i in range(1, 13)}),
              patch.object(heads, 'observe_until_change', return_value=[]) as poll,
              patch('sys.stdout', new_callable=StringIO),
              patch('sys.stderr', new_callable=StringIO)):
            heads.main()
        poll.assert_called_once_with([11, 12], None, 0)

    def test_parent_mode_reports_merge_and_preserves_partial_failure(self):
        import check_pr_heads as heads
        import json
        from io import StringIO
        from unittest.mock import patch
        pull = dict(number=9, headRefOid='a' * 40, state='MERGED')
        response = {'data': {'repository': {'pr9': pull}}}
        with (patch('sys.argv', ['check_pr_heads.py', '--parents']),
              patch.object(heads.inventory, 'parent_queue', return_value={i: [str(i)] for i in range(1, 13)}),
              patch.object(heads, 'gh_json', return_value=response) as read,
              patch('sys.stdout', new_callable=StringIO) as out,
              patch('sys.stderr', new_callable=StringIO) as err):
            self.assertEqual(heads.main(), 2)
        read.assert_called_once()
        data = json.loads(out.getvalue())
        self.assertEqual(len(data), 10)
        self.assertEqual(data[8]['checked_children'], ['9'])
        self.assertIn('REVIEW merged parent #9', err.getvalue())
        self.assertFalse(data[0]['available'])

    def test_watch_stops_on_merge_closure_or_unavailable(self):
        import check_pr_heads as heads
        from unittest.mock import patch

        def response(state):
            pull = dict(number=9, headRefOid='a' * 40, state=state)
            return {'data': {'repository': {'pr9': pull}}}

        for state in ('MERGED', 'CLOSED', None):
            with (self.subTest(state=state),
                  patch.object(heads, 'gh_json', side_effect=[response('OPEN'), response(state) if state else None]),
                  patch.object(heads.time, 'sleep') as sleep):
                row, = heads.observe_until_change([9], None, 300)
                self.assertEqual(row.get('state'), state)
                self.assertEqual(row['available'], state is not None)
                sleep.assert_called_once_with(40)

    def test_watch_caps_last_sleep_and_returns_latest_head(self):
        import check_pr_heads as heads
        from unittest.mock import call, patch
        reads = [{'data': {'repository': {'pr9': dict(number=9, headRefOid=c * 40, state='OPEN')}}}
                 for c in 'abc']
        with (patch.object(heads, 'gh_json', side_effect=reads),
              patch.object(heads.time, 'monotonic', side_effect=[0, 1, 42, 51]),
              patch.object(heads.time, 'sleep') as sleep):
            row, = heads.observe_until_change([9], None, 50)
            self.assertEqual(row['head'], 'c' * 40)
            self.assertEqual(sleep.call_args_list, [call(40), call(8)])


class FlagAuditTests(unittest.TestCase):
    def setUp(self):
        self.row = dict(path='proofs/mo-42.lean', state='OPEN', head_file='match',
                        main_file='absent', main='1'*40)
        self.pull = dict(baseRefName='main', changedFiles=1, files=dict(
            totalCount=1, nodes=[dict(path=self.row['path'], changeType='ADDED')]))
        self.main = dict(oid=self.row['main'], review0=dict(oid='2'*40), review1=dict(oid='3'*40))
        self.cache = {}

    def read(self, **changes):
        return heads.statement_hold({**self.row, **changes}, self.pull, self.main, self.cache)

    def test_flag_at_exact_revision_and_reuse_only_identical_review_blobs(self):
        entry = dict(date='2026-11-30', reason='Review\nthis statement')
        first, second = heads.REVIEW_PATHS
        data = {first: {'flagged': {}}, second: {'flagged': {'mo-42': entry}}}
        with patch.object(heads.pipeline, 'review_records', return_value=(data, [])) as load:
            self.assertEqual(self.read(), dict(flag_hold='held', flag_date=entry['date'],
                             flag_reason='Review this statement', flag_source=second, flag_blob='3'*40))
            self.assertEqual(self.read(main='7'*40)['flag_hold'], 'held')
            load.assert_called_once_with({first: '2'*40, second: '3'*40},
                                         heads.inventory.ROOT, revision='1'*40)
            self.main['review1']['oid'] = '8'*40
            load.return_value = ({first: {'flagged': {}}, second: {'flagged': {}}}, [])
            self.assertEqual(self.read(main='4'*40), {'flag_hold': 'no_flag'})
            self.assertEqual(load.call_count, 2)

    def test_flag_is_an_exact_key_not_a_root_prefix_or_a_truth_test(self):
        first, second = heads.REVIEW_PATHS
        data = {first: {'flagged': {'mo-42': None}}, second: {'flagged': {'mo-42': {}}}}
        with patch.object(heads.pipeline, 'review_records', return_value=(data, [])):
            self.assertEqual(self.read()['flag_source'], first)
            for name in ('mo-42-c2', 'mo-42.R1.H1'):
                path = f'proofs/{name}.lean'
                self.pull['files']['nodes'][0]['path'] = path
                self.assertEqual(self.read(path=path), {'flag_hold': 'no_flag'})

    def test_does_not_apply_to_replacements_reductions_or_closed_prs(self):
        with patch.object(heads.pipeline, 'review_records') as load:
            for changes in (dict(main_file='match'), dict(main_file='different'),
                            dict(path='reductions/mo-42.R1.lean'), dict(state='CLOSED'), dict(state='MERGED')):
                self.assertEqual(self.read(**changes), {'flag_hold': 'not_applicable'})
            self.assertEqual(self.read(main_file='unknown'), {'flag_hold': 'unknown'})
            self.assertEqual(self.read(head_file='absent'), {'flag_hold': 'unknown'})
            self.pull['files']['nodes'][0]['changeType'] = 'MODIFIED'
            self.assertEqual(self.read(), {'flag_hold': 'unknown'})
            load.assert_not_called()

    def test_missing_corrupt_or_unexpected_blob_cannot_clear_a_flag(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        first, second = heads.REVIEW_PATHS
        empty = b'{"flagged":{}}'
        with (TemporaryDirectory() as tmp, patch.object(heads.inventory, 'ROOT', Path(tmp)),
              patch.object(heads.pipeline.on_main, 'fetch_blob', return_value=None),
              patch.object(heads.pipeline.on_main, 'native_blobs', return_value=None),
              patch.object(heads.pipeline.on_main, 'pinned_raw_blobs', return_value={})):
            (Path(tmp) / first).parent.mkdir()
            (Path(tmp) / first).write_bytes(empty)
            self.main['review0']['oid'] = heads.blob_id(empty)
            for value in (None, b'not JSON', b'{"flagged":[]}', b'{}', empty):
                self.cache.clear()
                if value is not None:
                    (Path(tmp) / second).write_bytes(value)
                # The last case has valid JSON under the wrong blob ID.
                self.main['review1']['oid'] = '3'*40 if value in (None, empty) else heads.blob_id(value)
                with self.subTest(value=value):
                    self.assertEqual(self.read(), {'flag_hold': 'unknown'})
        del self.main['review1']
        self.assertEqual(self.read(), {'flag_hold': 'unknown'})

    def test_audit_uses_main_and_head_from_one_response(self):
        head = dict(oid='4'*40, file=dict(oid=heads.blob_id(b'proof')), statusCheckRollup=dict(state='SUCCESS'))
        pr = dict(self.pull, number=9, headRefOid=head['oid'], state='OPEN',
                  commits=dict(nodes=[dict(commit=head)]))
        entries = [dict(name=p.split('/')[1], oid=self.main[f'review{i}']['oid'])
                   for i, p in enumerate(heads.REVIEW_PATHS)]
        target = dict(oid=self.main['oid'], f9=None, content=dict(object=dict(entries=entries)))
        response = dict(data=dict(repository=dict(pr9=pr, ref=dict(target=target))),
                        errors=[dict(type='NOT_FOUND', path=['repository', 'ref', 'target', 'f9'])])
        first, second = heads.REVIEW_PATHS
        flags = {first: {'flagged': {'mo-42': {}}}, second: {'flagged': {}}}
        with (patch.object(heads, 'gh_json', return_value=response) as get,
              patch('pathlib.Path.read_bytes', return_value=b'proof'),
              patch.object(heads.pipeline, 'review_records', return_value=(flags, []))):
            row, = heads.audit_heads([9], {9: self.row['path']}, holds=True)
            self.assertEqual((row['ci'], row['flag_hold']), ('SUCCESS', 'held'))
            query = get.call_args.kwargs['fields'][1]
            self.assertIn('changeType', query)
            self.assertIn('content:file(path:"content")', query.split('refs/heads/main')[1])
            self.assertIn('entries { name oid }', query)
            self.assertNotIn(second, query)
            entries.pop()
            row, = heads.audit_heads([9], {9: self.row['path']}, holds=True)
            self.assertEqual((row['ci'], row['flag_hold']), ('SUCCESS', 'unknown'))

    def test_cli_fails_incomplete_review_without_losing_file_results(self):
        from io import StringIO
        row = dict(self.row, available=True, ci='SUCCESS', number=9, flag_hold='unknown')
        with (patch('sys.argv', ['check_pr_heads.py', '--audit', '--holds', '9']),
              patch.object(heads.inventory, 'read', return_value={row['path']: dict(pr=9)}),
              patch.object(heads, 'audit_heads', return_value=[row]),
              patch('sys.stdout', new_callable=StringIO) as out):
            self.assertEqual(heads.main(), 2)
            self.assertEqual(json.loads(out.getvalue()), [row])


class AuditTests(unittest.TestCase):
    def read(self, commit='a', error='NOT_FOUND', missing=True):
        from check_pr_heads import audit_heads, blob_id
        head = dict(oid=commit*40, file=dict(oid=blob_id(b'proof')),
                    statusCheckRollup=dict(state='SUCCESS'))
        pr = dict(number=4, headRefOid='a'*40, state='OPEN',
                  commits=dict(nodes=[dict(commit=head)]))
        target = dict(oid='b'*40)
        if missing:
            target['f4'] = None
        response = dict(data=dict(repository=dict(pr4=pr, ref=dict(target=target))))
        if error:
            response['errors'] = [dict(type=error, path=['repository', 'ref', 'target', 'f4'])]
        with patch('check_pr_heads.gh_json', side_effect=[None, response]) as read, \
                patch('pathlib.Path.read_bytes', return_value=b'proof'):
            rows = list(audit_heads([1, 2, 3, 4], {n: f'proofs/p{n}.lean' for n in range(1, 5)}))
        self.assertEqual(read.call_count, 2)
        self.assertTrue(all(not r['available'] for r in rows[:3]))
        return rows[3]

    def test_scoped_missing_file_after_unavailable_batch(self):
        row = self.read()
        self.assertEqual((row['head_file'], row['main_file'], row['ci']),
                         ('match', 'absent', 'SUCCESS'))

    def test_wrong_commit_cannot_supply_checks_or_blob(self):
        row = self.read(commit='c')
        self.assertEqual((row['head_file'], row['ci']), ('unknown', 'unknown'))

    def test_transport_or_schema_errors_do_not_establish_absence(self):
        self.assertEqual(self.read(error='FORBIDDEN')['main_file'], 'unknown')
        self.assertEqual(self.read(error=None, missing=False)['main_file'], 'unknown')

    def test_other_file_on_main(self):
        from check_pr_heads import file_status
        self.assertEqual(file_status({'f': {'oid': 'c'*40}}, 'f', 'd'*40), 'different')
        self.assertEqual(file_status({'f': {}}, 'f', 'd'*40), 'unknown')

    def test_parent_audit_selects_only_tracked_files(self):
        import check_pr_heads as heads
        with (patch('sys.argv', ['check_pr_heads.py', '--parents', '--audit']),
              patch.object(heads.inventory, 'parent_queue', return_value={}) as parents,
              patch('builtins.print')):
            self.assertEqual(heads.main(), 0)
            parents.assert_called_once_with(heads.inventory.ROOT, include_external=False)
