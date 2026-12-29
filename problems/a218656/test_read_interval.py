"""Regression tests for the finite A218656 certificates and their two external gaps."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

if __package__:
    from . import read_interval as reader
else:
    import read_interval as reader


class IntervalTest(unittest.TestCase):
    def test_file_boundaries(self):
        expected = 100000
        seen = set()
        gaps = []
        for interval in reader.RANGES:
            if expected in reader.UPSTREAM:
                gaps.append(expected)
                expected += 2000
            self.assertEqual(interval.start, expected)
            for start, stop, filename in interval.spans():
                self.assertEqual(start, expected)
                self.assertLess(start, stop)
                self.assertNotIn(filename, seen)
                seen.add(filename)
                source = (reader.DIRECTORY / filename).read_text()
                blocks = list(reader.BLOCK.finditer(source))
                self.assertTrue(blocks)
                for block in blocks:
                    label, offset, length = map(int, block.groups()[:3])
                    self.assertEqual((label, offset), (expected, expected))
                    self.assertEqual(length, len(block[4].split(",")))
                    self.assertGreater(length, 0)
                    expected += length
                self.assertEqual(expected, stop)
            self.assertEqual(expected, interval.stop)
        self.assertEqual(gaps, [100000, 200000])

    def test_external_files_are_optional_and_pinned(self):
        for start, option in [(100000, "--first-proof"), (200000, "--second-proof")]:
            with self.subTest(start=start):
                with self.assertRaisesRegex(SystemExit, f"No interval certificate for n = {start}"):
                    reader.main([str(start)])
                with self.assertRaisesRegex(ValueError, "Unexpected upstream proof"):
                    reader.main([option, __file__, str(start)])

    def test_samples_on_either_side_of_a_split(self):
        expected = {202000: 183626, 208999: 208426, 209000: 205335}
        # Only check the outer blocks needed for these three arithmetic tests.
        for n, x in expected.items():
            first_range = reader.RANGES[3]
            low, _, filename = next(s for s in first_range.spans() if s[0] <= n < s[1])
            source = (reader.DIRECTORY / filename).read_text()
            block = next(m for m in reader.BLOCK.finditer(source)
                         if int(m[2]) <= n < int(m[2]) + int(m[3]))
            start = int(block[2])
            self.assertGreaterEqual(start, low)
            data = reader.decode_blocks(block[0], start, start + int(block[3]))
            self.assertEqual(data[n][0], x)
            self.assertGreater(data[n][1], 0)

    def test_query_errors_do_not_print_partial_results(self):
        buffer = io.StringIO()
        with patch.object(reader, "section", return_value={202000: (183626, 8)}):
            with redirect_stdout(buffer), self.assertRaisesRegex(SystemExit, "n = 200000"):
                reader.main(["202000", "200000"])
        self.assertEqual(buffer.getvalue(), "")

    def test_altered_blocks_fail(self):
        lo, _, filename = next(reader.RANGES[3].spans())
        block = reader.BLOCK.search((reader.DIRECTORY / filename).read_text())
        end = lo + int(block[3])
        raw = int(block[4].split(",")[0], 16)
        self.assertEqual(reader.Certificate(raw).witness(lo), 183626)
        for value in (0, raw >> 8, raw & 255, raw | (1 << (raw.bit_length() + 64))):
            with self.subTest(value=value), self.assertRaises(ValueError):
                reader.Certificate(value).witness(lo)
        for text in ("", block[0].replace("Cov 202000", "Cov 202001"),
                     block[0].replace("202000 16", "202000 15"),
                     block[0] + "\n" + block[0]):
            with self.subTest(prefix=text[:50]), self.assertRaises(ValueError):
                reader.decode_blocks(text, lo, end)

    def test_invalid_certificates(self):
        with self.assertRaisesRegex(ValueError, "Unterminated"):
            reader.Certificate((1 << 320) - 1).integer()
        for p in (1, 4, 99980001, 10**8, 10**8 + 1, 2**304):
            with self.subTest(p=p), self.assertRaises(ValueError):
                reader.Certificate(0).verify(p)


if __name__ == "__main__":
    unittest.main()
