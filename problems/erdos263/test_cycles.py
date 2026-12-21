"""Independent controls for transition classification and overlap certificates."""
import ast
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import unittest

from cycles import audit, certificate, extend, independent, ranking, recurrent, trim, verify
from overlap import ancestors


class CyclesTests(unittest.TestCase):
    def test_enumeration(self):
        with tempfile.TemporaryDirectory() as d:
            exe = Path(d) / 'triples'
            subprocess.run(['g++', '-std=c++17', Path(__file__).with_name('Triples.cpp'),
                            '-o', exe], check=True)
            data = subprocess.check_output([exe, '16'], text=True)
        direct = {(a, b, c) for a, b, c in product(range(1, 17), repeat=3)
                  if not a == b == c and ancestors((a*a, b*b, c*c))[0]}
        self.assertEqual(direct, set(independent(16)))
        self.assertEqual(direct, {tuple(map(int, row.split())) for row in data.splitlines()})
        self.assertIn((8, 8, 1), direct)  # zero discriminant

    def test_certificate(self):
        self.assertIsNone(certificate((16384, 16384, 16384, 1089)))
        self.assertIsNone(certificate((1, 1, 1, 1)))
        w = (4, 36, 36, 324)
        p = certificate(w)
        self.assertIsNotNone(p)
        self.assertTrue(verify(w, p))

    def test_scc(self):
        edges = [(1, 2), (2, 1), (2, 3), (3, 4), (4, 3), (4, 5)]
        self.assertEqual(recurrent(edges), ([(1, 2), (2, 1), (3, 4), (4, 3)], 2))
        self.assertEqual(trim(edges), edges[:-1])
        self.assertIn((1, 1, 1, 2), set(extend([(1, 1, 2)], 2)))

    def test_boundary(self):
        edges = list(independent(72))
        self.assertFalse(recurrent([e for e in edges if max(e) <= 71])[0])
        self.assertEqual(audit(edges, 72), (1585, 1, 24, 17, 167, 0, 0))

    def test_lean_table(self):
        lean = Path(__file__).with_name("Cycles.lean").read_text()
        size = int(lean.split("theorem checked : Table ")[1].split()[0])
        rows = ast.literal_eval(lean.split("def rows : List ℕ := ")[1].splitlines()[0])
        self.assertEqual(rows, ranking(size))
        def score(a, b):
            return rows[a-1] // 32**(b-1) % 32
        for a, b, c in independent(size):
            self.assertLess(score(a, b), score(b, c))
