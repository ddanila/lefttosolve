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
