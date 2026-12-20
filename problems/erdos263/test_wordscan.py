"""Reconstruct the search tree from the small C++ certificate stream."""
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import unittest

from mergers import primes
from words import primitive


class StreamTests(unittest.TestCase):
    def test_replay(self):
        with tempfile.TemporaryDirectory() as directory:
            binary = Path(directory) / "scan"
            subprocess.run(["g++", "-std=c++17", "-O2", Path(__file__).with_name("WordScan.cpp"),
                            "-o", binary], check=True)
            result = subprocess.run([binary, "10", "500"], capture_output=True,
                                    text=True, check=True)
        allowed = set(primes(500))
        steps = [x*x for x in range(1, 11)]
        live = set(product(steps, repeat=2))
        rows = iter(result.stderr.splitlines())
        for summary in result.stdout.splitlines():
            size, depth, count, removed, changes, largest = map(int, summary.split())
            self.assertEqual(size, 10)
            live = {w+(e,) for w in live for e in steps}
            used = set()
            for _ in range(removed):
                n, start, p, *word = map(int, next(rows).split())
                self.assertEqual(n, depth)
                self.assertTrue(0 <= start <= n-3)
                self.assertIn(p, allowed)
                used.add(p)
                live.remove(tuple(word))
                suffix = primitive(tuple(word[start:]))
                height = -sum(suffix[:-1])
                states = set(range(p))
                for d in suffix[:-1]:
                    inverse = pow(height, -1, p)
                    height += d
                    states = {x*(x+height)*inverse % p for x in states}
                self.assertNotIn(-suffix[-1] % p, states)
            self.assertEqual(max(used), largest)
            self.assertEqual(len(live), count)
            self.assertEqual(sum(w[-1] != w[-2] for w in live), changes)
        self.assertIsNone(next(rows, None))
        self.assertEqual((depth, count, changes), (5, 150, 0))
