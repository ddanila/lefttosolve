"""Check both ways of reading the finite A231577 witnesses."""

import unittest
from unittest.mock import patch

if __package__:
    from . import unpack
else:
    import unpack


class CoverageTest(unittest.TestCase):
    def test_intervals_and_exceptions_partition_the_range(self):
        ordinary = {row[0]: row for row in unpack.witnesses()}
        full = list(unpack.all_witnesses())
        self.assertEqual(len(ordinary), 79991)
        self.assertEqual([row[0] for row in full], list(range(20005, 100001)))
        self.assertEqual(set(range(20005, 100001)) - ordinary.keys(), unpack.EXCLUDED)
        self.assertEqual([r for r in full if r[0] in ordinary], list(ordinary.values()))

    def test_exceptional_rows(self):
        data = list(unpack.exceptions())
        self.assertEqual([(n, x) for n, x, _, _ in data], [
            (25291, 5106), (28348, 4874), (38891, 4786),
            (48568, 4631), (61943, 7149),
        ])
        for n, x, y, p in data:
            self.assertEqual(n, x + y)
            self.assertEqual(p, 2 ** x + y * (y + 1) // 2)

    def test_malformed_exception(self):
        path = unpack.DIRECTORY / f"{unpack.BASE}H3.R1.H2.lean"
        text = path.read_text()
        for new in ("pos_of 61943 0 ", "pos_of 61943 61943 ", "pos_of 48568 7149 ", ""):
            with self.subTest(new=new), patch.object(
                unpack.Path, "read_text", return_value=text.replace("pos_of 61943 7149 ", new)
            ):
                with self.assertRaises(ValueError):
                    list(unpack.exceptions())

    def test_coverage_rejects_missing_or_duplicate_inputs(self):
        row = (20005, 1, 20004, 200090012)
        for rows in ([row], [row, row]):
            with self.subTest(count=len(rows)), patch.object(unpack, "witnesses", return_value=rows):
                with self.assertRaises(ValueError):
                    list(unpack.all_witnesses())


if __name__ == "__main__":
    unittest.main()
