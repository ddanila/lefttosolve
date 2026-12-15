"""Offline regression checks for pinned source reads."""
import io
import unittest
from contextlib import redirect_stdout, redirect_stderr
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import read_lead as lead


class InputReads(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        (self.directory / 'statements').mkdir()
        self.paths = ['statements/' + name + '.lean' for name in 'abc']
        self.snapshot = {'commit': 'a'*40, 'inputs': {
            path: lead.on_main.blob_id(path.encode()) for path in self.paths}}
        (self.directory / self.paths[2]).write_text(self.paths[2])

    def inspect(self, live):
        output = io.StringIO()
        with redirect_stdout(output), redirect_stderr(io.StringIO()):
            result = lead.read(self.paths, self.snapshot, self.directory, live)
        return result, output.getvalue()

    def test_bad_remote_stops_requests_but_keeps_local_results(self):
        for bad in (None, b'wrong source'):
            with patch.object(lead.on_main, 'fetch_blob', side_effect=[None, bad, None]) as fetch:
                result, output = self.inspect(True)
                self.assertEqual(fetch.call_count, 3)
                self.assertTrue(fetch.call_args_list[-1].kwargs['local_only'])
                self.assertEqual(result, 1)
                self.assertNotIn('wrong source', output)
                self.assertIn(self.paths[2], output)

    def test_offline_rejects_stale_file_and_reads_local_git(self):
        (self.directory / self.paths[0]).write_text('stale')
        with patch.object(lead.on_main, 'fetch_blob', side_effect=[None, self.paths[1].encode()]) as fetch:
            result, output = self.inspect(False)
            self.assertTrue(all(call.kwargs['local_only'] for call in fetch.call_args_list))
            self.assertEqual(result, 1)
            self.assertNotIn('stale', output)
            self.assertIn(self.paths[1], output)

    def test_matching_remote_and_local(self):
        with patch.object(lead.on_main, 'fetch_blob',
                          side_effect=[None, self.paths[0].encode(), self.paths[1].encode()]):
            result, output = self.inspect(True)
            self.assertEqual(result, 0)
            self.assertEqual(output.count(self.snapshot['commit']), 3)
