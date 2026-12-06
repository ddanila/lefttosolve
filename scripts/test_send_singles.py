"""No-network tests of the single pull request chooser."""
import unittest

import on_main
import send_singles

PROOF = b'theorem x : True := trivial\n'
HEAD = f'`{on_main.blob_id(PROOF)[:10]}` (proof Git blob)'


class Choosing(unittest.TestCase):
    def choose(self, rivals='None recorded', tree=(), statements=('statements/mo-1.lean',), skip=(), head=HEAD):
        take, left = send_singles.choose([('proofs/mo-1.lean', '31000', head, rivals)], dict.fromkeys(tree, 'x'),
                                         set(statements), set(skip), read=lambda path: PROOF)
        return take, dict(left)

    def test_a_free_checked_unrivalled_file_is_filed_with_its_receipt(self):
        take, left = self.choose()
        self.assertEqual(take, {'proofs/mo-1.lean': (PROOF, '31000')})
        self.assertEqual(left, {})

    def test_each_reason_to_leave_a_file_out(self):
        for arguments, reason in ((dict(rivals='[#7](https://github.com/x/pull/7)'), 'rival'),
                                  (dict(head='`0000000000` (proof Git blob)'), 'not the checked'),
                                  (dict(tree=['proofs/mo-1.lean']), 'main already has'),
                                  (dict(statements=[]), 'statements/mo-1.lean is not on main'),
                                  (dict(skip=['proofs/mo-1.lean']), 'already has a pull request')):
            take, left = self.choose(**arguments)
            self.assertEqual(take, {}, arguments)
            self.assertIn(reason, left['proofs/mo-1.lean'])

    def test_the_body_names_the_root_problem_and_the_receipt(self):
        body = send_singles.body_of('oeis-a1.R1.H2', '31000', 'codex', 'gpt-6')
        self.assertIn('Problem: https://lefttosolve.com/p/oeis-a1\n', body)
        self.assertIn('https://lefttosolve.com/r/31000', body)
        self.assertIn('/p/OeisA91591.conjecture\n', send_singles.body_of('OeisA91591.conjecture.R1.H2.R1.H3', '1', 'a', 'm'))
        self.assertTrue(body.startswith('Lease: none\nAgent: codex\nModel: gpt-6\n'))


if __name__ == '__main__':
    unittest.main()
