import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from wiki_leads import read_leads


class WikiLeadsTest(unittest.TestCase):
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

    def test_offline_without_saved_list_uses_no_network(self):
        with TemporaryDirectory() as folder, patch('wiki_leads.fetch') as fetch:
            self.assertEqual(read_leads(Path(folder), 'ready', local_only=True),
                             {'source': 'unavailable'})
            fetch.assert_not_called()
