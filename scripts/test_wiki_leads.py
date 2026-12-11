import json
from subprocess import CompletedProcess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from wiki_leads import live_tree_paths, read_leads, screen_leads


class WikiLeadsTest(unittest.TestCase):
    def test_live_paths_cache_is_reused_only_at_the_advertised_commit(self):
        previous, current = 'a' * 40, 'b' * 40
        path = 'proofs/current.lean'
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            cache = directory / 'upstream-paths.json'
            cache.write_text(json.dumps({'commit': previous, 'paths': ['proofs/old.lean']}))
            with patch('on_main.advertised_main_revision', return_value=current), patch(
                'on_main.reuse_live_git_tree', return_value=None
            ) as reuse, patch(
                'on_main.native_main_tree', return_value=(current, 'c' * 40, {path: 'd' * 40})
            ) as fetch, patch('sys.stderr'):
                self.assertEqual(live_tree_paths(directory, directory), (current, [path]))
                self.assertEqual(live_tree_paths(directory, directory), (current, [path]))
            fetch.assert_called_once()
            reuse.assert_called_once()
            self.assertEqual(json.loads(cache.read_text()), {'commit': current, 'paths': [path]})

    def test_unverified_cache_does_not_count_as_live_paths(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            (directory / 'upstream-paths.json').write_text(
                json.dumps({'commit': 'a' * 40, 'paths': ['proofs/old.lean']})
            )
            with patch('on_main.advertised_main_revision', return_value=None), patch(
                'on_main.native_main_tree', return_value=None
            ):
                self.assertIsNone(live_tree_paths(directory, directory))

    def test_gateway_preserves_cache_and_defers_other_wiki_lists(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            leads = [{'id': 'example'}]
            with patch('wiki_leads.fetch', side_effect=[
                (leads, {'http_status': '200'}),
                (None, {'http_status': '502', 'retry-after': '600'}),
            ]) as fetch:
                live = read_leads(directory, 'reuse')
                cached = read_leads(directory, 'reuse')
                deferred = read_leads(directory, 'ready')
                offline = read_leads(directory, 'reuse', local_only=True)
            self.assertEqual(fetch.call_count, 2)
            self.assertEqual(live['source'], 'live')
            self.assertEqual(cached['source'], 'cache')
            self.assertEqual(cached['observed_utc'], live['observed_utc'])
            self.assertEqual(cached['leads'], leads)
            self.assertEqual(cached['http_status'], '502')
            self.assertEqual(deferred['source'], 'unavailable')
            self.assertEqual(deferred['next_retry_utc'], cached['next_retry_utc'])
            self.assertEqual(offline['leads'], leads)
            self.assertEqual(json.loads((directory / 'reuse.json').read_text())['leads'], leads)

    def test_later_page_keeps_its_own_cache_and_shares_cooldown(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            first = {'offset': 0, 'candidates': [{'openId': 1}]}
            later = {'offset': 50, 'candidates': [{'openId': 51}]}
            with patch('wiki_leads.fetch', side_effect=[
                (first, {'http_status': '200'}),
                (later, {'http_status': '200'}),
                (None, {'http_status': '429', 'retry-after': '600'}),
            ]) as fetch:
                read_leads(directory, 'reuse')
                read_leads(directory, 'reuse', offset=50)
                fallback = read_leads(directory, 'reuse', offset=50)
                first_cache = read_leads(directory, 'reuse')
            self.assertEqual(fetch.call_count, 3)
            self.assertEqual(fetch.call_args.args, ('reuse?ok=1&offset=50',))
            self.assertEqual(fallback['leads'], later)
            self.assertEqual(first_cache['leads'], first)
            self.assertEqual(first_cache['next_retry_utc'], fallback['next_retry_utc'])

    def test_offline_without_saved_list_uses_no_network(self):
        with TemporaryDirectory() as folder, patch('wiki_leads.fetch') as fetch:
            self.assertEqual(read_leads(Path(folder), 'ready', local_only=True),
                             {'source': 'unavailable'})
            fetch.assert_not_called()

    def test_screen_distinguishes_direct_proofs_reductions_and_sibling_declarations(self):
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            (directory / '12.lean').write_text('open OMA.S_demo\nopen OMA.S_other\n'
                                                'theorem OMA.solution : OMA.R_demo.H2 := by\n')
            payload = {'candidates': [
                {'openId': 12, 'target': 'proofs/demo.R1.H1.lean',
                 'openFile': 'reductions/demo.R1.lean', 'openName': 'OMA.R_demo.H1'},
                {'openId': 13, 'target': 'proofs/demo.R1.H2.lean',
                 'openFile': 'reductions/demo.R1.lean', 'openName': 'OMA.R_demo.H2'},
            ], 'items': [{'leaves': [
                {'node': 'other.R1.H1', 'file': 'reductions/other.R1.lean', 'ready': True},
                {'node': 'other.R1.H2', 'file': 'reductions/other.R1.lean', 'ready': False},
            ]}]}
            tree = ('reductions/demo.R1.lean\nreductions/demo.R1.H1.R2.lean\n'
                    'proofs/demo.R1.H2.lean\nproofs/demo.lean\n')
            with patch('wiki_leads.subprocess.run', side_effect=[
                CompletedProcess([], 0, 'abc\n'),
                CompletedProcess([], 0, tree),
            ]) as git:
                result = screen_leads(payload, directory, directory, 'HEAD')
            self.assertEqual(result['commit'], 'abc')
            first, second, third = result['candidates']
            self.assertFalse(first['proof_present'])
            self.assertEqual(first['ancestor_proof'], 'proofs/demo.lean')
            self.assertTrue(first['reduction_present'])
            self.assertTrue(first['prerequisite_present'])
            self.assertFalse(first['declaration_matches'])
            self.assertEqual(first['foreign_statements_opened'], ['OMA.S_other'])
            self.assertTrue(second['proof_present'])
            self.assertIsNone(second['declaration_matches'])
            self.assertFalse(third['prerequisite_present'])
            self.assertIsNone(third['ancestor_proof'])
            self.assertEqual(git.call_args.kwargs['env']['GIT_NO_LAZY_FETCH'], '1')
            with patch('wiki_leads.subprocess.run', side_effect=[
                CompletedProcess([], 0, 'abc\n'),
                CompletedProcess([], 0, tree),
            ]):
                result = screen_leads(payload, directory, directory, 'HEAD',
                                      include_unadapted=True)
            unadapted = result['candidates'][-1]
            self.assertEqual(unadapted['target'], 'proofs/other.R1.H2.lean')
            self.assertIsNone(unadapted['adaptation'])
