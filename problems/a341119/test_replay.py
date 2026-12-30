"""Cross-check the table parser and two different counting methods."""

import math
from pathlib import Path
import subprocess
import sys
import unittest

from direct import divisors, is_prime
from extract import load, parse, read_oeis


directory, binary = map(Path, sys.argv[1:])
upstream = directory / "live.lean"
source = directory / "a341119.gp.txt"
published = directory / "b341119.txt"


class Checks(unittest.TestCase):
    def test_table(self):
        rows = load(upstream, source, published).splitlines()
        self.assertEqual(len(rows), 10001)
        self.assertEqual(max(map(int, rows)), 126544254752916000)

    def test_index_order(self):
        text = upstream.read_text()
        with self.assertRaises(ValueError):
            parse(text.replace("tableBlock0, tableBlock1,", "tableBlock1, tableBlock0,", 1))

    def test_shifted_offset(self):
        with self.assertRaises(ValueError):
            parse(upstream.read_text().replace("index.val % 64", "index.val % 63"))

    def test_duplicate_row(self):
        with self.assertRaises(ValueError):
            read_oeis("# test\n0 1\n0 3")

    def test_divisors(self):
        for n in range(1, 132):
            self.assertEqual(sorted(divisors(n)), [d for d in range(1, n+1) if not n % d])
        with self.assertRaises(ValueError):
            divisors(137)

    def test_small_primes(self):
        for n in range(50000):
            expected = n > 1 and all(n % d for d in range(2, math.isqrt(n)+1))
            self.assertEqual(is_prime(n), expected)
        for composite in (2047, 1373653, 25326001, 3215031751, 341550071728321):
            self.assertFalse(is_prime(composite))

    def test_first_minima(self):
        cap = 300000
        counts = [0]*(cap+1)
        for d in range(3, cap+1):
            if is_prime(d-1):
                for n in range(d, cap+1, d):
                    counts[n] += 1
        first = {}
        for n in range(1, cap+1):
            first.setdefault(counts[n], n)
        vals = parse(upstream.read_text())
        self.assertGreater(len(first), 50)
        for k, n in first.items():
            self.assertEqual(vals[k], n)
        for k, n in enumerate(vals):
            if n <= cap:
                self.assertEqual(first[k], n)

    def rejected(self, content, why):
        p = subprocess.run([str(binary.resolve())], input=content, capture_output=True, text=True)
        self.assertEqual(p.returncode, 1)
        self.assertIn(why, p.stderr)

    def test_incomplete(self):
        self.rejected("1\n3\n6\n", "bad input")
        self.rejected("1\n3\n0\n", "out of range")
        self.rejected("1\n3\n274\n", "not 131-smooth")
        self.rejected("1\n3\n6 0\n", "format")
        self.rejected("1\n3\n144115188075855872\n", "out of range")
        self.rejected("1\n"*10002, "extra row")

    def test_wrong_count(self):
        self.rejected("1\n3\n4\n"+"6\n"*9998, "row 2 failed")

    def test_equal_quotient(self):
        self.rejected("1\n3\n16\n"+"6\n"*9998, "improvable at 2")
        self.rejected("1\n3\n6\n18\n"+"6\n"*9997, "row 4 failed")


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]])
