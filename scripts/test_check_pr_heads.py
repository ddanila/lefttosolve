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
