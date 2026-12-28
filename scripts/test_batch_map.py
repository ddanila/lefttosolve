"""Exercise the advisory batch file map and the live checks on its hits."""
import unittest
from argparse import Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import batch_map
import discovery
import on_main
import pipeline


ROOT = 'proofs/mo-101.lean'
LEAF = 'proofs/mo-101.R1.H2.lean'
OTHER = 'proofs/mo-102.lean'
REV = 'a' * 40
AT = 1798492997
DATA = dict(meta=f'map at {AT} read 1 nohead 1 files 2\n'.encode(),
            files=f'42\t{ROOT}\n42\t{OTHER}\n'.encode(),
            read=f'42 {REV}\n'.encode(), nohead=b'43\n')


def files(*paths, more=False):
    return dict(totalCount=len(paths) + int(more),
                pageInfo=dict(hasNextPage=more, endCursor='ABC' if more else None),
                nodes=[dict(path=p, changeType='ADDED') for p in paths])


def pull(**kw):
    return dict(dict(number=42, state='OPEN', headRefOid=REV, baseRefOid='b' * 40,
                     baseRefName='main', changedFiles=2, files=files(ROOT, OTHER)), **kw)


class SharedBatchMap(unittest.TestCase):
    def test_scanner_catches_an_unindexed_batch_and_keeps_failures_unknown(self):
        args = Namespace(live=True, pages=1, offset=0, limit=2, search_prs=True)
        statements = {ROOT: '∃ n : ℕ, n < 8', OTHER: '∃ n : ℕ, n < 8'}
        pr = pull(files=files(ROOT, 'proofs/mo-101.R1.H1.lean'))
        with (TemporaryDirectory() as tmp, patch.object(pipeline, 'CACHE', Path(tmp) / 'cache'),
              patch.object(discovery, 'recent_files', return_value={}),
              patch.object(discovery, 'proof_index', return_value={}),
              patch.object(discovery, 'sources', return_value=statements),
              patch.object(discovery, 'pending', side_effect=lambda chunk, *_: dict.fromkeys(chunk)),
              patch.object(pipeline, 'queue', side_effect=lambda chunk: dict.fromkeys(chunk, 'no pending receipt')),
              patch.object(discovery, 'search_files', side_effect=lambda ids: ({}, set(ids))),
              patch.object(batch_map, 'load', side_effect=[{42: {ROOT}}, None]),
              patch.object(on_main, 'gh_json', return_value=dict(data=dict(repository=dict(p42=pr))))):
            leads, blocked = pipeline.shortlist([[ROOT, OTHER], []], {}, {}, args, {}, 100)
            self.assertIn('PR #42', blocked[ROOT]['reason'])
            self.assertEqual([(r['path'], r['screen']) for r in leads], [(OTHER, 'screen')])
            leads, blocked = pipeline.shortlist([[ROOT, OTHER], []], {}, {}, args, {}, 100)
            self.assertEqual(blocked, {})
            self.assertCountEqual([row['screen'] for row in leads], ['unknown', 'unknown'])

    def test_map_counts_and_membership(self):
        self.assertEqual(batch_map.parse(DATA, AT), {42: {ROOT, OTHER}})
        for change in (dict(read=b''), dict(nohead=b'42\n'),
                       dict(read=b'42 bad\n'), dict(files=b'44\tx\n42\ty\n'),
                       dict(files=b'42\tx\n42\tx\n'), dict(files=b'42\tbad\n'),
                       dict(meta=b'map at 1 read 1 nohead 1 files 2\n')):
            with self.subTest(change=change), self.assertRaises(ValueError):
                batch_map.parse({**DATA, **change}, AT)

    def test_pin_newest_tag_and_recheck_cache_bytes(self):
        def ref(at, sha):
            return {'ref': f'refs/tags/oma-open-batches/map/{at}',
                    'object': {'type': 'commit', 'sha': sha}}

        refs = [ref(AT, REV), ref(AT + 3600, 'd' * 40), ref(AT - 10, 'e' * 40)]
        tree = dict(sha=REV, truncated=False,
                    tree=[dict(path=p, type='blob', mode='100644', size=len(r),
                               sha=on_main.blob_id(r)) for p, r in DATA.items()])
        blobs = {on_main.blob_id(x): x for x in DATA.values()}
        with (TemporaryDirectory() as tmp,
              patch.object(on_main, 'gh_json', side_effect=[refs, tree] * 3),
              patch.object(on_main, 'pinned_raw_blobs', return_value=blobs) as get):
            root = Path(tmp)
            self.assertEqual(batch_map.load(root, AT)[42], {ROOT, OTHER})
            self.assertEqual(get.call_args.args[0], REV)
            self.assertEqual(batch_map.load(root, AT)[42], {ROOT, OTHER})
            self.assertEqual(get.call_count, 1)
            (root / on_main.blob_id(DATA['files'])).write_bytes(b'wrong')
            self.assertEqual(batch_map.load(root, AT)[42], {ROOT, OTHER})
            self.assertEqual(get.call_count, 2)
            self.assertEqual(set(get.call_args.args[1]), {'files'})
        with (patch.object(on_main, 'gh_json', side_effect=[refs, dict(tree, truncated=True)]),
              TemporaryDirectory() as tmp):
            self.assertIsNone(batch_map.load(Path(tmp), AT))

    def check(self, row, *, index=None, more=(), complete=(LEAF,), targets=(LEAF,)):
        if index is None:
            index = {42: {ROOT}}
        response = dict(data=dict(repository=dict(p42=row)))
        with (patch.object(batch_map, 'load', return_value=index),
              patch.object(on_main, 'gh_json', side_effect=[response, *more]) as api):
            result = discovery.check_batch_map(targets, {}, set(complete), Path('.'))
            if api.called:
                self.assertIn('changeType', api.call_args_list[0].kwargs['fields'][1])
            return result

    def test_hidden_batch_blocks_enclosing_proof_with_no_search_match(self):
        found, complete = self.check(pull())
        self.assertEqual(complete, {LEAF})
        self.assertEqual(found[ROOT], 42)
        self.assertIn('PR #42', discovery.classify(LEAF, {}, {}, found))
        # A map hit can still block when the primary search was incomplete.
        self.assertEqual(self.check(pull(), complete=())[1], set())

    def test_stale_entry_never_blocks_a_new_file(self):
        for pr in (pull(state='CLOSED'), pull(state='MERGED'), pull(baseRefName='dev')):
            self.assertEqual(self.check(pr), ({}, {LEAF}))
        changed = pull(headRefOid='e' * 40, files=files(OTHER, 'proofs/extra.lean'))
        found, complete = self.check(changed)
        self.assertNotIn(ROOT, found)
        self.assertEqual(complete, {LEAF})
        deleted = pull()
        deleted['files']['nodes'][0]['changeType'] = 'DELETED'
        self.assertNotIn(ROOT, self.check(deleted)[0])

    def test_live_hit_needs_whole_diff_and_stable_revisions(self):
        for pr in (None, pull(number=99), pull(changedFiles=3), pull(state=''),
                   pull(files=files(ROOT, ROOT)), pull(headRefOid=None)):
            self.assertEqual(self.check(pr, complete=(LEAF, OTHER), targets=(LEAF, OTHER)),
                             ({}, {OTHER}))
        row = pull(files=files(OTHER, more=True))
        page = pull(files=dict(files(ROOT), totalCount=2))
        def follow(pr):
            return dict(data=dict(repository=dict(pullRequest=pr)))
        self.assertEqual(self.check(row, more=[follow(page)])[0][ROOT], 42)
        for changed in ({'headRefOid': 'e' * 40}, {'baseRefOid': 'c' * 40}):
            self.assertEqual(self.check(row, more=[follow(dict(page, **changed))]), ({}, set()))

    def test_exact_root_including_dots_and_siblings(self):
        target = 'proofs/Foo.x.R2.H1.lean'
        sibling = 'proofs/Foo.x.R2.H2.lean'
        paths = {42: {sibling}}
        result = self.check(pull(files=files(OTHER, sibling)), index=paths, targets=(target,), complete=())
        self.assertIn(sibling, result[0])
        self.assertEqual(result[1], set())
        self.assertEqual(self.check(pull(), index={42: {'proofs/mo-101-c2.lean'}}), ({}, {LEAF}))


if __name__ == '__main__':
    unittest.main()
