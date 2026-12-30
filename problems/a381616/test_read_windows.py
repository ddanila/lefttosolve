import unittest

import read_windows as proof


class WindowChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = proof.DEFAULT.read_text(encoding='utf-8')
        cls.t, cls.v, cls.bound = proof.sparse_schedule(cls.text)

    def test_schedule(self):
        divs = proof.check_rows(self.t, self.v, self.bound)
        self.assertEqual(len(divs), 376)
        self.assertEqual(len(self.t), 12207)
        self.assertEqual(self.t[-2:], [6702927, 6703470])
        self.assertEqual(self.v[-2:], [5174, 139807])
        self.assertEqual(proof.check_runs(self.text, self.t, self.v), 409)

    def test_witnesses(self):
        rows = list(proof.witnesses(self.text, self.t, self.v))
        self.assertEqual([x[0] for x in rows], list(range(344, 753)))
        self.assertEqual(rows[542 - 344], (542, 6702927, 5174, 6703470, 139807))
        self.assertTrue(all(u - t - 1 == n for n, t, _, u, _ in rows))

    def test_duplicate_or_jumbled_chunk(self):
        for changed in (self.text.replace('clockAt0Data', 'clockAt1Data', 1),
                        self.text.replace('numberAt0Data', 'nData', 1),
                        self.text.replace('12207, 6703470', '12207, 6703471', 1)):
            with self.assertRaises(ValueError):
                proof.sparse_schedule(changed)

    def test_invalid_last_run_index(self):
        raw = self.text.split('indexForData : ℕ := 0x')[1].splitlines()[0]
        changed = self.text.replace(raw, raw[:-4] + '3fff', 1)
        with self.assertRaisesRegex(ValueError, 'length'):
            proof.check_runs(changed, self.t, self.v)

    def test_non_coprime_selection(self):
        with self.assertRaisesRegex(ValueError, 'blocked choice'):
            proof.check_rows([1, 2, 3, 6], [1, 2, 3, 4], 3)

    def test_failure_to_select_a_ready_composite(self):
        # Four becomes available at position 7 after the 2 at position 2.
        with self.assertRaisesRegex(ValueError, 'unblocked'):
            proof.check_exclusions([1, 2, 3, 8], [1, 2, 3, 4], {2: [1, 3]})
        proof.check_exclusions([1, 2, 3, 7], [1, 2, 3, 4], {2: [1, 3]})

    def test_reject_extra_packed_data(self):
        data = 'private def sampleData : ℕ := 0x121\n'
        self.assertEqual(proof.unpack(data, 'sample', 3, 4), [1, 2, 1])
        with self.assertRaises(ValueError):
            proof.unpack(data, 'sample', 2, 4)


if __name__ == '__main__':
    unittest.main()
