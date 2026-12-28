"""No-network tests of the comparison with upstream main."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import on_main

OURS = b'theorem x : True := trivial\n'


class AuditReads(unittest.TestCase):
    def test_exact_step_audit_reports_merged_root_instead_of_free_leaf(self):
        leaf = 'proofs/Erdos1.variant.R2.H3.R1.H2.lean'
        parent = 'proofs/Erdos1.variant.R2.H3.lean'
        root = 'proofs/Erdos1.variant.lean'
        args = ['on_main.py', '--ancestors', leaf]
        with patch.object(on_main.sys, 'argv', args), patch.object(
            on_main, 'queue_cooldown', return_value=None
        ), patch.object(
            on_main, 'main_tree', return_value={root: 'root-blob'}
        ) as tree, patch('builtins.print') as output:
            with self.assertRaises(SystemExit) as exit_status:
                on_main.main()
        self.assertEqual(exit_status.exception.code, 3)
        self.assertEqual(tree.call_args.kwargs['paths'], [leaf, parent, root])
        lines = [call.args[0] for call in output.call_args_list]
        self.assertIn(f'COVERED {leaf}: enclosing proof {root} exists at blob root-blob', lines)
        self.assertFalse(any(line.startswith(f'FREE {leaf}:') for line in lines))

    def test_explicit_paths_without_local_files_report_pinned_presence(self):
        asked = ['on_main.py', 'proofs/missing.lean', 'statements/present.lean']
        with patch.object(on_main.sys, 'argv', asked), patch.object(
            on_main, 'queue_cooldown', return_value=None
        ), patch.object(
            on_main, 'main_tree', return_value={'statements/present.lean': 'pinned-blob'}
        ) as tree, patch('builtins.print') as output:
            with self.assertRaises(SystemExit) as exit_status:
                on_main.main()
        self.assertEqual(exit_status.exception.code, 0)
        self.assertEqual(tree.call_args.args[0], ['proofs', 'statements'])
        lines = [call.args[0] for call in output.call_args_list]
        self.assertIn('FREE proofs/missing.lean: main has no file at this path', lines)
        self.assertIn('PRESENT statements/present.lean: upstream blob pinned-blob', lines)

    def test_exact_audit_can_switch_transport_once(self):
        path = 'statements/present.lean'
        for preferred in ([], ['--git-head']):
            with self.subTest(preferred=preferred), patch.object(
                on_main.sys, 'argv', ['on_main.py', '--fallback', *preferred, path]
            ), patch.object(
                on_main, 'queue_cooldown', return_value=None
            ), patch.object(
                on_main, 'native_main_tree', return_value=None if preferred else ('head', 'tree', {})
            ) as native, patch.object(
                on_main, 'main_tree', return_value={} if preferred else None
            ) as rest, patch('builtins.print') as output:
                with self.assertRaises(SystemExit) as result:
                    on_main.main()
            self.assertEqual(result.exception.code, 0)
            native.assert_called_once_with([path], git_repo=on_main.ROOT.parent / 'open-math-agents', blob_cache=None)
            rest.assert_called_once()
            self.assertTrue(any(f'FREE {path}:' in call.args[0] for call in output.call_args_list))

    def test_exact_audit_never_falls_back_after_verified_absence(self):
        path = 'statements/missing.lean'
        with patch.object(on_main.sys, 'argv', ['on_main.py', '--fallback', path]), patch.object(
            on_main, 'queue_cooldown', return_value=None
        ), patch.object(
            on_main, 'main_tree', return_value={}
        ), patch.object(on_main, 'native_main_tree') as native, patch('builtins.print'):
            with self.assertRaises(SystemExit) as result:
                on_main.main()
        self.assertEqual(result.exception.code, 0)
        native.assert_not_called()

    def test_native_audit_remains_available_during_rest_cooldown(self):
        path = 'statements/missing.lean'
        for flags, result_tree, code in (
            (['--git-head'], ('head', 'tree', {}), 0),
            (['--fallback'], ('head', 'tree', {}), 0),
            (['--git-head', '--fallback'], None, 1),
        ):
            with self.subTest(flags=flags), patch.object(
                on_main.sys, 'argv', ['on_main.py', *flags, path]
            ), patch.object(
                on_main, 'queue_cooldown', return_value='server cooldown'
            ), patch.object(
                on_main, 'native_main_tree', return_value=result_tree
            ) as native, patch.object(on_main, 'main_tree') as rest, patch('builtins.print'):
                with self.assertRaises(SystemExit) as result:
                    on_main.main()
            self.assertEqual(result.exception.code, code)
            native.assert_called_once_with([path], git_repo=on_main.ROOT.parent / 'open-math-agents', blob_cache=None)
            rest.assert_not_called()

    def test_native_audit_reuses_live_objects_before_fetch(self):
        path = 'statements/a.lean'
        pinned, root = 'a' * 40, 'b' * 40
        sha = on_main.blob_id(OURS)
        cache = {}
        with TemporaryDirectory() as repo, patch.object(
            on_main, 'bounded_read',
            side_effect=[f'{pinned}\trefs/heads/main\n'.encode(), root.encode(), OURS],
        ) as read, patch.object(on_main, 'snapshot_tree', return_value={path: sha}) as local, patch('builtins.print'):
            result = on_main.native_main_tree([path], git_repo=Path(repo), blob_cache=cache)
        self.assertEqual(result, (pinned, root, {path: sha}))
        self.assertEqual(cache, {sha: OURS})
        local.assert_called_once_with(Path(repo), pinned, [path])
        self.assertIn('ls-remote', read.call_args_list[0].args[0])
        self.assertEqual(read.call_count, 3)

    def test_stale_checkout_falls_back_to_fresh_fetch_and_uses_its_commit(self):
        old, fresh, root = 'a' * 40, 'b' * 40, 'c' * 40
        paths = ['proofs/a.lean']
        with TemporaryDirectory() as repo, patch.object(
            on_main, 'bounded_read',
            side_effect=[f'{old}\trefs/heads/main\n'.encode(), None, b'', b'',
                         f'{fresh}\n{root}\n'.encode()],
        ) as read, patch.object(on_main, 'snapshot_tree', return_value={}) as local, patch('builtins.print'):
            self.assertEqual(on_main.native_main_tree(paths, git_repo=Path(repo)), (fresh, root, {}))
        self.assertIn('fetch', read.call_args_list[3].args[0])
        self.assertEqual(local.call_count, 1)
        self.assertEqual(local.call_args.args[1:], (fresh, paths))

    def test_native_audit_uses_only_exact_paths_at_canonical_live_ref(self):
        pinned = '0' * 40
        tree_sha = '1' * 40
        paths = ['proofs/a.lean', 'proofs/b.lean']
        with patch.object(on_main, 'bounded_read',
                          side_effect=[b'', b'', f'{pinned}\n{tree_sha}\n'.encode()]) as read, patch.object(
            on_main, 'snapshot_tree', return_value={}
        ) as local, patch.object(on_main, 'gh_json') as gh, patch('builtins.print'):
            self.assertEqual(on_main.native_main_tree(paths), (pinned, tree_sha, {}))
        fetch = read.call_args_list[1]
        self.assertEqual(fetch.args[0][-2:],
                         [f'https://github.com/{on_main.UPSTREAM}.git', 'refs/heads/main'])
        self.assertEqual(fetch.kwargs['timeout'], 75)
        self.assertEqual(local.call_args.args[1:], (pinned, paths))
        gh.assert_not_called()

    def test_native_audit_defers_on_failed_fetch_or_missing_tree(self):
        for responses, tree_checked in (([b'', None], False), ([b'', b'', b'invalid'], False),
                                        ([b'', b'', b'0' * 40 + b'\n' + b'1' * 40], True)):
            with self.subTest(responses=responses), patch.object(
                on_main, 'bounded_read', side_effect=responses
            ), patch.object(on_main, 'snapshot_tree', return_value=None) as local, patch.object(on_main, 'reuse_live_git_tree', return_value=None), patch('sys.stderr'):
                self.assertIsNone(on_main.native_main_tree(['proofs/a.lean'], git_repo=Path('clone')))
                self.assertEqual(local.called, tree_checked)

    def test_reuse_tree_requires_objects_for_exact_live_ref(self):
        pinned = '0' * 40
        root = '1' * 40
        path = 'proofs/a.lean'
        with TemporaryDirectory() as repo, patch.object(
            on_main, 'bounded_read',
            side_effect=[f'{pinned}\trefs/heads/main\n'.encode(), root.encode()],
        ) as read, patch.object(on_main, 'snapshot_tree', return_value={}) as local, patch('builtins.print'):
            self.assertEqual(on_main.reuse_live_git_tree(Path(repo), [path]), (pinned, root, {}))
        self.assertIn('ls-remote', read.call_args_list[0].args[0])
        self.assertIn(f'{pinned}^{{tree}}', read.call_args_list[1].args[0])
        local.assert_called_once_with(Path(repo), pinned, [path])

    def test_reuse_tree_defers_if_live_commit_is_missing_locally(self):
        pinned = '0' * 40
        with TemporaryDirectory() as repo, patch.object(
            on_main, 'bounded_read',
            side_effect=[f'{pinned}\trefs/heads/main\n'.encode(), None],
        ), patch.object(on_main, 'snapshot_tree') as local:
            self.assertIsNone(on_main.reuse_live_git_tree(Path(repo), ['proofs/a.lean']))
        local.assert_not_called()

    def test_native_snapshot_fetches_unique_blobs_and_records_missing_paths(self):
        present = 'statements/present.lean'
        missing = 'proofs/missing.lean'
        sha = on_main.blob_id(OURS)
        with patch.object(on_main, 'bounded_read', side_effect=[b'', OURS]) as read:
            self.assertEqual(on_main.native_blobs('clone', [sha, sha]), {sha: OURS})
        self.assertIn('--stdin', read.call_args_list[0].args[0])
        self.assertEqual(read.call_args_list[0].kwargs['input'], (sha + '\n').encode())
        with TemporaryDirectory() as parent:
            dest = Path(parent) / 'snapshot'
            on_main.save_native_snapshot(dest, 'head', 'root-tree', [present, missing],
                                         {present: sha}, {sha: OURS})
            self.assertEqual((dest / present).read_bytes(), OURS)
            self.assertFalse((dest / missing).exists())
            self.assertEqual(json.loads((dest / 'manifest.json').read_text()),
                             dict(commit='head', tree='root-tree', paths={present: sha, missing: None}))

    def test_checker_bundle_uses_the_same_native_snapshot(self):
        path = 'reductions/parent.R1.lean'
        with TemporaryDirectory() as temporary:
            sources = [path, *on_main.CHECKER_FILES]
            for missing in (None, 'tools/oma_guard.lean'):
                with self.subTest(missing=missing):
                    dest = Path(temporary) / ('incomplete' if missing else 'bundle')
                    argv = ['on_main.py', '--git-head', '--save-blobs', str(dest), '--checker-files', path]
                    blobs = {on_main.blob_id(p.encode()): p.encode() for p in sources if p != missing}
                    tree = {value.decode(): sha for sha, value in blobs.items()}
                    def read(paths, *, blob_cache, git_repo):
                        self.assertEqual(paths, sources)
                        blob_cache.update(blobs)
                        return 'commit', 'tree', tree
                    with patch.object(on_main.sys, 'argv', argv), patch.object(
                        on_main, 'native_main_tree', side_effect=read
                    ), patch('builtins.print'), self.assertRaises(SystemExit) as result:
                        on_main.main()
                    if missing:
                        self.assertIn(missing, result.exception.code)
                        self.assertFalse(dest.exists())
                    else:
                        self.assertEqual(result.exception.code, 0)
                        manifest = json.loads((dest / 'manifest.json').read_text())
                        self.assertEqual(manifest['commit'], 'commit')
                        self.assertEqual(manifest['paths'], tree)
                        self.assertEqual((dest / 'tools/oma_guard.lean').read_text(), 'tools/oma_guard.lean')

    def test_native_snapshot_does_not_return_unverified_bytes(self):
        sha = on_main.blob_id(OURS)
        with patch.object(on_main, 'bounded_read', side_effect=[b'', b'wrong']), patch('sys.stderr'):
            self.assertIsNone(on_main.native_blobs('clone', [sha]))

    def test_native_snapshot_recovers_pinned_bytes_when_blob_fetch_fails(self):
        revision, tree_sha = '0' * 40, '1' * 40
        sha = on_main.blob_id(OURS)
        path = 'statements/a.lean'
        tree = {path: sha, 'statements/copy.lean': sha}
        cache = {}
        with patch.object(on_main, 'bounded_read', side_effect=[
            b'', b'', f'{revision}\n{tree_sha}\n'.encode(), OURS,
        ]) as read, patch.object(on_main, 'snapshot_tree', return_value=tree), patch.object(
            on_main, 'native_blobs', return_value=None
        ), patch('builtins.print'):
            self.assertEqual(on_main.native_main_tree(list(tree), blob_cache=cache),
                             (revision, tree_sha, tree))
        self.assertEqual(cache, {sha: OURS})
        self.assertEqual(read.call_count, 4)
        self.assertEqual(read.call_args.args[0][-1],
                         f'https://raw.githubusercontent.com/{on_main.UPSTREAM}/{revision}/{path}')

    def test_raw_recovery_rejects_mismatched_bytes_and_respects_bundle_deadline(self):
        sha = on_main.blob_id(OURS)
        tree = {'statements/a.lean': sha}
        with patch.object(on_main, 'bounded_read', return_value=b'wrong'), patch('sys.stderr'):
            self.assertIsNone(on_main.pinned_raw_blobs('0' * 40, tree))
        with patch.object(on_main, 'monotonic', side_effect=[0, 15]), patch.object(
            on_main, 'bounded_read'
        ) as read, patch('sys.stderr'):
            self.assertIsNone(on_main.pinned_raw_blobs('0' * 40, tree))
        read.assert_not_called()

    def test_native_blob_read_does_not_fall_back_to_rest(self):
        with patch.object(on_main, 'bounded_read', return_value=None), patch.object(on_main, 'gh_json') as gh:
            self.assertIsNone(on_main.fetch_blob('1' * 40, 'clone', local_only=True))
        gh.assert_not_called()

    def test_reads_both_folders_from_one_commit(self):
        with patch.object(on_main, 'gh_json', side_effect=[
            {'object': {'sha': 'pinned'}},
            {'tree': [{'path': 'a.lean', 'sha': 'blob'}]},
            {'tree': []},
        ]) as read:
            self.assertEqual(on_main.main_tree(), {'proofs/a.lean': 'blob'})
        self.assertEqual([call.args[0].rsplit('/', 1)[-1] for call in read.call_args_list],
                         ['main', 'pinned:proofs', 'pinned:reductions'])

    def test_live_audit_uses_local_objects_only_for_the_verified_head(self):
        pinned = '0' * 40
        with patch.object(on_main, 'gh_json', return_value={'object': {'sha': pinned}}) as gh:
            with patch.object(on_main, 'snapshot_tree', return_value={}) as local:
                self.assertEqual(on_main.main_tree(git_repo='clone'), {})
        gh.assert_called_once()
        local.assert_called_once_with('clone', pinned, on_main.FOLDERS)

    def test_live_audit_falls_back_when_the_pinned_tree_is_missing(self):
        pinned = '0' * 40
        with patch.object(on_main, 'gh_json', side_effect=[
            {'object': {'sha': pinned}}, {'tree': [{'path': 'a.lean', 'sha': 'blob'}]},
        ]) as gh:
            with patch.object(on_main, 'snapshot_tree', return_value=None):
                self.assertEqual(on_main.main_tree(('proofs',), git_repo='clone'),
                                 {'proofs/a.lean': 'blob'})
        self.assertEqual(gh.call_count, 2)

    def test_exact_audit_without_local_tree_uses_pinned_file_lookup(self):
        pinned = '0' * 40
        path = 'proofs/a.lean'
        blob = '1' * 40
        for response, expected in (
            (on_main.NOT_FOUND, {}),
            (None, None),
            ({'type': 'file', 'path': 'proofs/other.lean', 'sha': blob}, None),
            ({'type': 'file', 'path': path, 'sha': blob}, {path: blob}),
        ):
            with self.subTest(response=response), patch.object(
                on_main, 'gh_json', side_effect=[{'object': {'sha': pinned}}, response]
            ) as gh, patch.object(on_main, 'snapshot_tree', return_value=None):
                self.assertEqual(on_main.main_tree(('proofs',), git_repo='clone', paths=[path]),
                                 expected)
                gh.assert_called_with(f'repos/{on_main.UPSTREAM}/contents/{path}?ref={pinned}',
                                      allow_missing=True)

    def test_exact_lookup_distinguishes_404_from_gateway_failure(self):
        for status, expected in ((404, on_main.NOT_FOUND), (502, None)):
            result = subprocess.CompletedProcess([], 1, f'HTTP/2 {status}\n\n', '')
            with self.subTest(status=status), patch.object(
                on_main, 'queue_cooldown', return_value=None
            ), patch.object(on_main.subprocess, 'run', return_value=result) as run, patch('sys.stderr'):
                self.assertIs(on_main.gh_json('path', allow_missing=True), expected)
                run.assert_called_once()

    def test_a_pinned_blob_can_be_read_locally_without_lazy_fetch(self):
        sha = on_main.blob_id(OURS)
        with patch.object(on_main, 'bounded_read', return_value=OURS) as local:
            with patch.object(on_main, 'gh_json') as gh:
                self.assertEqual(on_main.fetch_blob(sha, 'clone'), OURS)
        local.assert_called_once_with(['git', '--no-lazy-fetch', '-C', 'clone', 'cat-file', 'blob', sha])
        gh.assert_not_called()

    def test_incomplete_tree_leaves_audit_unknown(self):
        with patch.object(on_main, 'gh_json', side_effect=[
            {'object': {'sha': 'pinned'}}, {'tree': []}, {'truncated': True, 'tree': []},
        ]):
            self.assertIsNone(on_main.main_tree())

    def test_timeout_returns_without_retrying(self):
        with patch.object(on_main, 'queue_cooldown', return_value=None), patch.object(
            on_main.subprocess, 'run', side_effect=subprocess.TimeoutExpired('gh', 15)
        ) as run:
            self.assertIsNone(on_main.gh_json('path'))
        run.assert_called_once()

    def test_gateway_with_retry_after_records_throttle_without_retrying(self):
        result = subprocess.CompletedProcess([], 1, 'HTTP/2 502 Bad Gateway\nRetry-After: 1800\n'
                                             'X-GitHub-Request-Id: ABCD\n\n', '')
        with patch.object(on_main, 'queue_cooldown', return_value=None), patch.object(
            on_main.subprocess, 'run', return_value=result
        ) as run, patch.object(on_main, 'record_throttle') as record, patch('sys.stderr') as output:
            self.assertIsNone(on_main.gh_json('path'))
        diagnostic = output.write.call_args_list[0].args[0]
        self.assertIn('HTTP/2 502', diagnostic)
        self.assertIn('X-GitHub-Request-Id: ABCD', diagnostic)
        self.assertIn('Retry-After: 1800', diagnostic)
        run.assert_called_once()
        record.assert_called_once_with(on_main.SCAN_COOLDOWN, 1800)

    def test_timeout_preserves_partial_gateway_headers(self):
        error = subprocess.TimeoutExpired('gh', 15, output=(
            b'HTTP/2 502 Bad Gateway\r\nRetry-After: 120\r\n'
            b'X-GitHub-Request-Id: ABCD\r\nSet-Cookie: private\r\n\r\n'))
        with patch.object(on_main, 'queue_cooldown', return_value=None), patch.object(
            on_main.subprocess, 'run', side_effect=error
        ) as run, patch.object(on_main, 'record_throttle') as record, patch('sys.stderr') as output:
            self.assertIsNone(on_main.gh_json('path', allow_missing=True))
        diagnostic = output.write.call_args_list[0].args[0]
        for field in ('timed out after 15s', 'HTTP/2 502', 'Retry-After: 120', 'X-GitHub-Request-Id: ABCD'):
            self.assertIn(field, diagnostic)
        self.assertNotIn('private', diagnostic)
        run.assert_called_once()
        record.assert_called_once_with(on_main.SCAN_COOLDOWN, 120)

    def test_success_parses_body_after_headers(self):
        result = subprocess.CompletedProcess([], 0, 'HTTP/2 200 OK\n\n{"object": {"sha": "pinned"}}', '')
        with patch.object(on_main, 'queue_cooldown', return_value=None), patch.object(
            on_main.subprocess, 'run', return_value=result
        ):
            self.assertEqual(on_main.gh_json('path'), {'object': {'sha': 'pinned'}})

    def test_snapshot_disables_lazy_fetch(self):
        with patch.object(on_main, 'bounded_read',
                          return_value=b'100644 blob abcd\tproofs/a.lean\0') as read:
            self.assertEqual(on_main.snapshot_tree('clone', 'revision', ['proofs']),
                             {'proofs/a.lean': 'abcd'})
        read.assert_called_once_with(['git', '--no-lazy-fetch', '-C', 'clone', 'ls-tree',
                                      '-rz', 'revision', '--', 'proofs'])

    def test_missing_pr_inventory_is_unknown(self):
        with patch.object(on_main, 'gh_json', return_value={'login': 'owner'}), patch.object(
            on_main, 'bounded_read', side_effect=[b'{"submissions":[]}', None]
        ):
            self.assertIsNone(on_main.our_pull_requests())


    def test_inventory_recovers_only_accepted_prs_still_marked_waiting(self):
        account = b'{"submissions":[{"id":"a","pr":6,"state":"accepted"},' \
                  b'{"id":"archived","pr":9,"state":"accepted"},{"id":"live","pr":7,"state":"sent"}]}'
        with patch.object(on_main, 'gh_json', return_value={'login': 'owner'}), patch.object(
            on_main, 'bounded_read', side_effect=[account, b'{"submissions":[]}']
        ):
            open_prs, accepted = on_main.our_pull_requests({'6'})
        self.assertEqual(open_prs['proofs/live.lean'], 7)
        self.assertEqual(accepted['proofs/a.lean'], 6)
        self.assertNotIn('proofs/archived.lean', accepted)

    def test_accepted_readme_row_requires_exact_upstream_bytes(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            path = 'proofs/a.lean'
            (root/'proofs').mkdir()
            (root/path).write_bytes(OURS)
            (root/'PLAN.md').write_text(
                '# Plan\n\n## Waiting on the platform\n'
                '| [A](problems/a/README.md) | proof [#6](https://github.com/lefttosolve2/open-math-agents/pull/6) |'
                '\n\n## Finished\n'
                '| [B](problems/b/README.md) | proof [#9](https://github.com/lefttosolve2/open-math-agents/pull/9) |\n'
            )
            for upstream, expected in ((on_main.blob_id(OURS), 3), ('other-blob', 0)):
                with self.subTest(upstream=upstream), patch.object(on_main.sys, 'argv', ['on_main.py']), patch.object(
                    on_main, 'ROOT', root
                ), patch.object(on_main, 'queue_cooldown', return_value=None), patch.object(
                    on_main, 'our_pull_requests', return_value=({}, {path: 6})
                ) as inventory, patch.object(on_main, 'main_tree', return_value={path: upstream}), patch(
                    'builtins.print'
                ) as output, self.assertRaises(SystemExit) as result:
                    on_main.main()
                self.assertEqual(result.exception.code, expected)
                inventory.assert_called_once_with({'6'})
                messages = [str(call.args[0]) for call in output.call_args_list]
                self.assertEqual(any(line.startswith('LANDED') for line in messages), expected == 3)


class Counting(unittest.TestCase):
    def test_comments_and_whitespace_are_not_counted(self):
        self.assertEqual(on_main.counted('a b\n  c -- note\n/- block /- nested -/ still -/d'), 4)

    def test_the_replacement_rule_needs_five_percent_and_twenty_characters(self):
        self.assertTrue(on_main.shorter(380, 400))
        self.assertFalse(on_main.shorter(381, 400))      # under 5%
        self.assertFalse(on_main.shorter(90, 105))       # under 20 characters
        self.assertFalse(on_main.shorter(400, 400))

    def test_the_blob_id_is_gits(self):
        git = subprocess.run(['git', 'hash-object', '--stdin'], input=OURS, capture_output=True).stdout.decode().strip()
        self.assertEqual(on_main.blob_id(OURS), git)


class Judging(unittest.TestCase):
    LONG = ('theorem x : True := by\n'+'  have h : True := trivial\n'*20+'  exact h\n').encode()

    def judge(self, path, tree, theirs=None, where='#7'):
        return on_main.judge(path, OURS, tree, where, lambda sha: theirs)

    def test_a_path_missing_from_main_needs_nothing(self):
        self.assertIsNone(self.judge('proofs/a.lean', {}))

    def test_our_exact_file_on_main_has_landed(self):
        self.assertTrue(self.judge('proofs/a.lean', {'proofs/a.lean': on_main.blob_id(OURS)}).startswith('LANDED'))

    def test_a_longer_rival_on_main_means_refile_as_a_replacement(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, self.LONG)
        self.assertTrue(line.startswith('REFILE AS SHORTER proofs/a.lean (#7)'), line)
        self.assertIn('not the solve', line)

    def test_a_shorter_proof_with_only_a_site_receipt_waits_for_the_verdict(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, self.LONG, where='receipt 9')
        self.assertTrue(line.startswith('SHORTER, RECEIPT QUEUED proofs/a.lean (receipt 9)'), line)

    def test_missing_attribution_blocks_a_shorter_recommendation(self):
        for where in ('#7', 'receipt 9'):
            for item in (b'-- Source: original', b'--credit: @author'):
                with self.subTest(where=where, item=item):
                    old = b'/-!\n  ' + item + b'\n-/\n' + self.LONG
                    line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, old, where)
                    self.assertTrue(line.startswith('CHECK proofs/a.lean'), line)
                    self.assertIn('--check-headers OLD NEW', line)

    def test_header_comparison_normalizes_whitespace_but_preserves_case(self):
        old = '  -- Credit:   @A\n-- Source: https://example.org/A\n'
        new = '-- Source:\thttps://example.org/a\n-- Credit: @A\n-- note\n'
        self.assertEqual(on_main.attribution_headers(old) - on_main.attribution_headers(new),
                         {'-- Source: https://example.org/A'})

    def test_a_rival_of_similar_length_means_close(self):
        line = self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}, OURS+b'-- theirs\n')
        self.assertTrue(line.startswith('CLOSE proofs/a.lean (#7)'), line)

    def test_an_unreadable_rival_asks_for_a_measurement(self):
        self.assertTrue(self.judge('proofs/a.lean', {'proofs/a.lean': 'other'}).startswith('CHECK'))

    def test_a_different_reduction_on_main_cannot_be_replaced(self):
        line = self.judge('reductions/a.R1.lean', {'reductions/a.R1.lean': 'other'}, self.LONG)
        self.assertTrue(line.startswith('CLOSE reductions/a.R1.lean'), line)


class Plan(unittest.TestCase):
    def test_paths_and_receipts_are_read_from_the_waiting_table_only(self):
        plan = ('# Plan\n\n## Waiting on the platform\n\n| Problem | Pull request | Head |\n| --- | --- | --- |\n'
                '| [MO 1](proofs/mo-1.lean) | [Site receipt 31367](https://lefttosolve.com/r/31367) | `aa` |\n'
                '| [MO 2](proofs/mo-2.lean) | proof [#5](https://github.com/x/pull/5) | `bb` |\n'
                '| [A3](problems/a3/README.md) | proof [#6](https://github.com/x/pull/6) | `cc` |\n'
                '\n## Parked\n\n| [MO 9](proofs/mo-9.lean) | x | y |\n')
        self.assertEqual(on_main.waiting_paths(plan), {'proofs/mo-1.lean': 'receipt 31367', 'proofs/mo-2.lean': ''})


if __name__ == '__main__':
    unittest.main()
