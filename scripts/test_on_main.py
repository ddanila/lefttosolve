"""No-network tests of the comparison with upstream main."""
import subprocess
import unittest

import on_main

OURS = b'theorem x : True := trivial\n'


class Counting(unittest.TestCase):
    def test_comments_and_whitespace_are_not_counted(self):
        self.assertEqual(on_main.counted('a b\n  c -- note\n/- block /- nested -/ still -/d'), 4)

    def test_the_replacement_rule_needs_five_percent_and_twenty_characters(self):
        self.assertTrue(on_main.shorter(380, 400))
        self.assertFalse(on_main.shorter(381, 400))      # under 5%
        self.assertFalse(on_main.shorter(90, 105))       # under 20 characters
        self.assertFalse(on_main.shorter(400, 400))

    def test_the_blob_id_is_gits(self):
        git = subprocess.run(['git', 'hash-object', '--stdin'], input=OURS, capture_output=True).stdout.decode().strip()
        self.assertEqual(on_main.blob_id(OURS), git)


class Judging(unittest.TestCase):
    LONG = ('theorem x : True := by\n'+'  have h : True := trivial\n'*20+'  exact h\n').encode()

    def judge(self, path, tree, theirs=None, where='#7'):
        return on_main.judge(path, OURS, tree, where, lambda sha: theirs)

    def test_a_path_missing_from_main_needs_nothing(self):
        self.assertIsNone(self.judge('proofs/a.lean', {}))

    def test_our_exact_file_on_main_has_landed(self):
        self.assertTrue(self.judge('proofs/a.lean', {'proofs/a.lean': on_main.blob_id(OURS)}).startswith('LANDED'))

    def test_a_longer_rival_on_main_means_refile_as_a_replacement(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, self.LONG)
        self.assertTrue(line.startswith('REFILE AS SHORTER proofs/a.lean (#7)'), line)
        self.assertIn('not the solve', line)

    def test_a_shorter_proof_with_only_a_site_receipt_waits_for_the_verdict(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, self.LONG, where='receipt 9')
        self.assertTrue(line.startswith('SHORTER, RECEIPT QUEUED proofs/a.lean (receipt 9)'), line)

    def test_a_rival_of_similar_length_means_close(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, OURS+b'-- theirs\n')
        self.assertTrue(line.startswith('CLOSE proofs/a.lean (#7)'), line)

    def test_an_unreadable_rival_asks_for_a_measurement(self):
        self.assertTrue(self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}).startswith('CHECK'))

    def test_a_different_reduction_on_main_cannot_be_replaced(self):
        line = self.judge('reductions/a.R1.lean', {'reductions/a.R1.lean': 'other'}, self.LONG)
        self.assertTrue(line.startswith('CLOSE reductions/a.R1.lean'), line)


class Plan(unittest.TestCase):
    def test_paths_and_receipts_are_read_from_the_waiting_table_only(self):
        plan = ('# Plan\n\n## Waiting on the platform\n\n| Problem | Pull request | Head |\n| --- | --- | --- |\n'
                '| [MO 1](proofs/mo-1.lean) | [Site receipt 31367](https://lefttosolve.com/r/31367) | `aa` |\n'
                '| [MO 2](proofs/mo-2.lean) | proof [#5](https://github.com/x/pull/5) | `bb` |\n'
                '| [A3](problems/a3/README.md) | proof [#6](https://github.com/x/pull/6) | `cc` |\n'
                '\n## Parked\n\n| [MO 9](proofs/mo-9.lean) | x | y |\n')
        self.assertEqual(on_main.waiting_paths(plan), {'proofs/mo-1.lean': 'receipt 31367', 'proofs/mo-2.lean': ''})


if __name__ == '__main__':
    unittest.main()
