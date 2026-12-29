"""Regression tests for the finite K230 embedding and startup trace."""
import unittest

from check_padding import BASE, ROOT, STEP, TABLE, check


class PaddingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (ROOT / "proofs" / f"{STEP}.lean").read_text()
        cls.base = (ROOT / "reductions" / f"{BASE}.lean").read_text()

    def altered(self, before, after):
        self.assertIn(before, self.source)
        self.assertNotEqual(before, after)
        with self.assertRaises(AssertionError):
            check(self.source.replace(before, after, 1), self.base)

    def test_complete_replay(self):
        self.assertEqual(check(self.source, self.base), (408419, 205, 460))

    def test_mismatched_table(self):
        literal = TABLE.search(self.base).group()
        self.altered(literal, literal[:-1] + str(1 - (int(literal[-1], 16) & 1)))

    def test_mismatched_reference(self):
        with self.assertRaisesRegex(AssertionError, "unrecognized reference"):
            check(self.source, self.base + " ")

    def test_wrong_halt_code(self):
        self.altered("q < 230 then q else 748", "q < 230 then q else 747")

    def test_wrong_state_count(self):
        self.altered("230 ≤ 748) exBase.choose", "230 ≤ 747) exBase.choose")

    def test_unmapped_state(self):
        self.altered("Live H h O (slot q) l.val r.val", "Live H h O q l.val r.val")

    def test_wrong_checkpoint(self):
        self.altered("some (94,0x68febd,0x25ad)", "some (94,0x68febc,0x25ad)")

    def test_wrong_exponent(self):
        self.altered("theorem bt0: brun 11", "theorem bt0: brun 12")

    def test_out_of_order(self):
        self.altered("theorem bt1: brun", "theorem bt2: brun")


if __name__ == "__main__":
    unittest.main()
