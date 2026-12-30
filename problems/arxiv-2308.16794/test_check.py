#!/usr/bin/env python3
"""Regression checks for the exact Appendix A verifier."""

import importlib.util
from fractions import Fraction as Q
from pathlib import Path
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("table_a1", Path(__file__).with_name("check.py"))
app = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(app)


class BoundsTest(unittest.TestCase):
    def test_log_monotone(self):
        for a in map(Q, ("1/123", "1/3", "1", "5/3", "2", "7", "4097")):
            lo, hi = app.log_bounds(a)
            self.assertLessEqual(lo, hi)
            lo_inv, hi_inv = app.log_bounds(1/a)
            self.assertLessEqual(lo + lo_inv, 0)
            self.assertGreaterEqual(hi + hi_inv, 0)
            self.assertLess(hi - lo, Q(1, 10**10))
            self.assertLess(hi, app.log_bounds(a+Q(1, 1000))[0])

    def test_exact_zero(self):
        self.assertEqual(app.log_bounds(Q(1)), (0, 0))
        with self.assertRaisesRegex(ValueError, "nonpositive"):
            app.log_bounds(Q(0))

    def test_first_row(self):
        limit, gap, (ell, _, _) = app.case(Q("0.100"), Q("0.170"),
                                           Q("0.810106"), *app.D_BOUNDS[0])
        self.assertEqual(ell, Q("0.309970"))
        self.assertGreater(gap, 0)
        self.assertTrue(Q("0.01288") < limit < Q("0.012889"))

    def test_zero_endpoint(self):
        # The last panel includes u > 1/2, hence v = 0.
        for z, band in zip((980085, 978448, 975719), app.D_BOUNDS):
            upper, margin, _ = app.case(Q("0.489"), Q("0.503"), Q(z, 10**6), *band)
            self.assertLess(upper, Q(1191, 100000))
            self.assertGreater(margin, 0)

    def test_bad_zeta(self):
        with self.assertRaisesRegex(ValueError, r"failed \(22\)"):
            app.case(Q("0.100"), Q("0.170"), Q("0.95"), *app.D_BOUNDS[0])

    def test_bad_bound(self):
        with self.assertRaisesRegex(ValueError, r"failed \(23\)"):
            app.verify([[100, 170, 810106, 807644, 803530, 1288]])

    def test_short_table(self):
        with self.assertRaisesRegex(ValueError, "panel lengths"):
            app.rows(r"\label{tab:rational} 100 & 101 & 2 & 3 & 4 & 1100 \end{tabular}")

    def test_altered_source(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td, "source.tex")
            p.write_text("changed")
            with self.assertRaisesRegex(ValueError, "digest"):
                app.get_tex(p)


if __name__ == "__main__":
    unittest.main()
