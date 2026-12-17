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


class FetchRecovery(unittest.TestCase):
    def test_timeout_imports_new_main_without_stale_fetch_head(self):
        from pathlib import Path
        import subprocess
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as tmp:
            src = Path(tmp) / 'source'
            dest = Path(tmp) / 'cache'
            src.mkdir()
            dest.mkdir()
            run = lint.git
            run('init', '-q', '-b', 'main', repo=src)
            run('config', 'uploadpack.allowFilter', 'true', repo=src)
            run('init', '-q', repo=dest)

            def commit():
                run('-c', 'user.name=Test', '-c', 'user.email=test@example.org',
                    'commit', '-qm', 'main', '--allow-empty', repo=src)
                return run('rev-parse', 'HEAD', repo=src).stdout.strip()

            old = commit()
            run('remote', 'add', 'origin', src.as_uri(), repo=dest)
            with patch.object(lint, 'CLONE', dest), patch.object(lint, 'UPSTREAM', src.as_uri()):
                self.assertEqual(lint.fetch_main(), old)
                (src / 'new').write_text('fresh')
                run('add', 'new', repo=src)
                new = commit()

                def stall(*args, **kwargs):
                    if args[0] == 'fetch' and 'origin' in args:
                        raise subprocess.TimeoutExpired('git', 75)
                    return run(*args, **kwargs)

                with patch.object(lint, 'git', side_effect=stall):
                    lint.refresh()
                self.assertEqual(run('rev-parse', 'HEAD').stdout.strip(), new)
                self.assertEqual((dest / 'new').read_text(), 'fresh')
                self.assertEqual(run('remote').stdout.split(), ['origin'])

    def test_failed_fallback_never_checks_out_stale_head(self):
        import subprocess

        def fail(*args, **kwargs):
            if args[0] == 'fetch':
                raise subprocess.TimeoutExpired('git', 75)
            self.assertNotIn(args[0], ('checkout', 'rev-parse'))

        with patch.object(lint, 'CLONE'), patch.object(lint, 'git', side_effect=fail):
            with self.assertRaises(subprocess.TimeoutExpired):
                lint.refresh()
