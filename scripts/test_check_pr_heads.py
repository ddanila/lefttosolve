import unittest

from check_pr_heads import observations, query_for


class PRHeadTests(unittest.TestCase):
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
