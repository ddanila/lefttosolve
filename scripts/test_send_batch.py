"""No-network tests of the batch chooser."""
import unittest

import on_main
import send_batch

PROOF = b'theorem x : True := trivial\n'
BLOB = on_main.blob_id(PROOF)[:10]


def row(path, rivals='None recorded', head=None, receipt='31000'):
    return (path, receipt, head or f'`{BLOB}` (proof Git blob)', rivals)


class Prerequisite(unittest.TestCase):
    def test_each_kind_of_file_needs_its_parent_on_main(self):
        for path, need in (('proofs/mo-1.lean', 'statements/mo-1.lean'),
                           ('proofs/oeis-a1.R1.H2.lean', 'reductions/oeis-a1.R1.lean'),
                           ('proofs/oeis-a1.R1.H2.R1.H3.lean', 'reductions/oeis-a1.R1.H2.R1.lean'),
                           ('reductions/oeis-a1.R1.lean', 'statements/oeis-a1.lean'),
                           ('reductions/oeis-a1.R1.H2.R1.lean', 'reductions/oeis-a1.R1.lean')):
            self.assertEqual(send_batch.prerequisite(path), need)


class Rows(unittest.TestCase):
    def test_only_receipt_rows_of_the_waiting_table_are_read(self):
        plan = ('# Plan\n\n## Waiting on the platform\n\n| Problem | Pull request | Head | Refreshes | Rivals | Next |\n'
                '| [MO 1](proofs/mo-1.lean) | [Site receipt 31367](https://lefttosolve.com/r/31367) | `aa11bb22cc` (proof Git blob) | 0 | None recorded | wait |\n'
                '| [MO 2](proofs/mo-2.lean) | proof [#5](https://github.com/x/pull/5) | `bb` | 1 | None | wait |\n'
                '\n## Parked\n| [MO 3](proofs/mo-3.lean) | [Site receipt 9](https://lefttosolve.com/r/9) | `cc` | 0 | None | x |\n')
        self.assertEqual(send_batch.rows(plan),
                         [('proofs/mo-1.lean', '31367', '`aa11bb22cc` (proof Git blob)', 'None recorded')])


class Choosing(unittest.TestCase):
    def choose(self, rows, tree=(), statements=('statements/mo-1.lean',), sent=()):
        take, left = send_batch.choose(rows, dict.fromkeys(tree, 'x'), set(statements), set(sent), read=lambda path: PROOF)
        return sorted(take), dict(left)

    def test_a_free_checked_unrivalled_file_goes_in(self):
        self.assertEqual(self.choose([row('proofs/mo-1.lean')]), (['proofs/mo-1.lean'], {}))

    def test_each_reason_to_leave_a_file_out(self):
        cases = [(dict(rows=[row('proofs/mo-1.lean', rivals='[#7](https://github.com/x/pull/7)')]), 'rival'),
                 (dict(rows=[row('proofs/mo-1.lean', rivals='Five verified open proofs')]), 'rival'),
                 (dict(rows=[row('proofs/mo-1.lean', head='`0000000000` (proof Git blob)')]), 'not the checked'),
                 (dict(rows=[row('proofs/mo-1.lean')], tree=['proofs/mo-1.lean']), 'main already has'),
                 (dict(rows=[row('proofs/mo-1.lean')], statements=[]), 'statements/mo-1.lean is not on main'),
                 (dict(rows=[row('proofs/a.R1.H1.lean')]), 'reductions/a.R1.lean is not on main'),
                 (dict(rows=[row('proofs/mo-1.lean')], sent=['proofs/mo-1.lean']), 'earlier batch')]
        for arguments, reason in cases:
            take, left = self.choose(**arguments)
            self.assertEqual(take, [], arguments)
            self.assertIn(reason, list(left.values())[0])

    def test_a_step_proof_goes_in_once_its_reduction_is_on_main(self):
        take, _ = self.choose([row('proofs/a.R1.H1.lean')], tree=['reductions/a.R1.lean'])
        self.assertEqual(take, ['proofs/a.R1.H1.lean'])

    def test_a_sha256_head_is_accepted_too(self):
        import hashlib
        head = f'`{hashlib.sha256(PROOF).hexdigest()[:16]}` (proof SHA-256)'
        self.assertEqual(self.choose([row('proofs/mo-1.lean', head=head)])[0], ['proofs/mo-1.lean'])


if __name__ == '__main__':
    unittest.main()
