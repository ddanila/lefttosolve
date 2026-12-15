"""Exercise checkout reuse without a remote."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import upstream_lint as lint


class PinnedLint(unittest.TestCase):
    def calls(self, head, status='', modified=0, revision='a'*40):
        def git(command, *args, **kwargs):
            return SimpleNamespace(stdout={'rev-parse': head, 'status': status}.get(command, ''),
                                   returncode=modified if command == 'diff' else 0)

        with patch.object(lint, 'CLONE') as clone, patch.object(lint, 'git', side_effect=git) as run:
            (clone / '.git').is_dir.return_value = True
            lint.refresh(revision)
            return [call.args[0] for call in run.call_args_list]

    def test_exact_clean_revision(self):
        self.assertEqual(self.calls('a'*40), ['rev-parse', 'status', 'diff'])

    def test_refresh_required(self):
        for calls in (self.calls('b'*40), self.calls('a'*40, ' M tools/lint.py'),
                      self.calls('a'*40, modified=1), self.calls('a'*40, revision=None)):
            self.assertIn('fetch', calls)
