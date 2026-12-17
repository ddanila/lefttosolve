"""Small independent checks for the suffix seat filter."""

import unittest

from seats import compatible_cost, fits, required_seats


class SuffixTests(unittest.TestCase):
    def test_compatible_cost(self):
        low = 511
        rows = {1: 5, 513: 1, 256: 2, 258: 4, 3: 6}
        for limit in (1, 2, 4, 5):
            cost = compatible_cost(rows, low, 6, limit)
            for used in range(low + 1):
                best = min((v for k, v in rows.items() if not k & used), default=7)
                self.assertLessEqual(cost(used), best)
                if limit > 4:
                    self.assertEqual(cost(used), best)
        self.assertEqual(compatible_cost({}, low, 6)(0), 7)

    def test_collective_budget(self):
        bounds = [compatible_cost(group, 7, 5) for group in
                  ({1: 0, 2: 3}, {1: 1, 4: 2})]
        self.assertFalse(fits(1, 4, bounds))
        self.assertTrue(fits(1, 5, bounds))
        self.assertTrue(fits(0, 1, bounds))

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
