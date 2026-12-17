"""Cross-check the bitset against explicit lists for the critical example."""

import unittest

from shifts import hits, worst


def sums(limit, first=2, ceiling=13):
    yield 0
    if limit:
        yield 1
    base = first
    while base**3 <= limit:
        for exponent in range(3, ceiling):
            term = base**exponent
            if term > limit:
                break
            for rest in sums(limit - term, base + 1, exponent):
                yield term + rest
        base += 1


class ShiftTests(unittest.TestCase):
    def test_critical(self):
        # 2^13 > 3499, so the initial exponent ceiling loses no choices.
        possible = set(sums(3499))
        bits = int.from_bytes(hits(3499), "little")
        self.assertEqual(bits, sum(1 << x for x in possible))
        self.assertEqual(
            [h for h in range(22) if 8399 - (91 - h) ** 2 in possible], [21]
        )
        self.assertEqual(2**9 + 3**5 + 14**3 + 70**2, 8399)
        self.assertEqual(worst(91), (21, 91, 118))


if __name__ == "__main__":
    unittest.main()
