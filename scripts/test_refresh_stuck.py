"""No-network tests of the refresh decision."""
import unittest

import refresh_stuck


class Decide(unittest.TestCase):
    def decide(self, state='open', runs=0, main=None, ours='a', refreshes=0, age=10**6):
        return refresh_stuck.decide(state, runs, main, ours, refreshes, age)

    def test_an_open_pull_request_without_a_check_is_refreshed_once(self):
        self.assertEqual(self.decide(), ('REFRESHED', True))

    def test_nothing_is_pushed_in_every_other_case(self):
        for arguments in (dict(state='merged'), dict(state='closed'), dict(runs=1), dict(main='a'), dict(main='b'),
                          dict(refreshes=1, age=30), dict(refreshes=2)):
            self.assertFalse(self.decide(**arguments)[1], arguments)

    def test_a_second_refresh_waits_an_hour_and_there_is_no_third(self):
        self.assertTrue(self.decide(refreshes=1, age=61)[1])
        self.assertIn('tell Danila', self.decide(refreshes=2)[0])

    def test_a_rival_on_main_is_named(self):
        self.assertIn('SOMEONE ELSE', self.decide(main='b')[0])
        self.assertIn('our file', self.decide(main='a')[0])


if __name__ == '__main__':
    unittest.main()
