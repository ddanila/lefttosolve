"""Small independent checks for the suffix seat filter."""

import unittest

from seats import required_seats


class SuffixTests(unittest.TestCase):
    def test_all_suffixes_and_budgets(self):
        # High bits hold deferred penalties, never additional seats.
        roots = [4, 3, 2]
        groups = {4: {1: 0}, 3: {0b100010: 2, 0b1100: 4}, 2: {0b11000: 1}}
        rents = [13, 17, 15, 11, 12]
        required = required_seats(roots, groups, rents, 4)
        for start, root in enumerate(roots):
            for budget in range(5):
                want = 0
                for seat, rent in enumerate(rents):
                    bit = 1 << seat
                    later = any(mask & bit and cost <= budget
                                for i in roots[start + 1:]
                                for mask, cost in groups[i].items())
                    if not later and rent - min(rents) > budget:
                        want |= bit
                self.assertEqual(required[root][budget], want)


if __name__ == "__main__":
    unittest.main()
