"""No-network tests of the single pull request chooser."""
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import on_main
import send_singles
import upstream_lint


def setUpModule():
    # The real lint fetches upstream main; these tests cover the sender, so every file passes it.
    for name, value in (('refresh', 'test'), ('lint', (True, []))):
        patcher = patch.object(upstream_lint, name, return_value=value)
        patcher.start()
        unittest.addModuleCleanup(patcher.stop)

PROOF = b'theorem x : True := trivial\n'
HEAD = f'`{on_main.blob_id(PROOF)[:10]}` (proof Git blob)'


class Choosing(unittest.TestCase):
    def test_exact_fallback_checks_parents_and_rejections(self):
        path = 'reductions/mo-1.R2.H2.R1.lean'
        clear = {path: None, 'proofs/mo-1.lean': None, 'proofs/mo-1.R2.H2.lean': None}
        with (patch('discovery.pending', return_value=clear) as pending,
              patch.object(on_main, 'our_pull_requests', return_value=({}, {})) as rejected):
            self.assertEqual(send_singles.exact_pending(path, 'ddanila'), {})
            self.assertEqual(pending.call_args.args[0], sorted(clear))
            rejected.assert_called_once_with(handle='ddanila', rejections_only=True)
            for result in (None, ({path: 10}, {})):
                rejected.return_value = result
                self.assertIsNone(send_singles.exact_pending(path, 'ddanila'))
            rejected.return_value = ({}, {})
            for result in (None, {}, {path: None}, {**clear, 'proofs/mo-1.lean': 42}):
                pending.return_value = result
                self.assertIsNone(send_singles.exact_pending(path, 'ddanila'))
            pending.return_value = clear
            self.assertIsNone(send_singles.exact_pending(path, 'someone-else'))


    def choose(self, rivals='None recorded', tree=(), statements=('statements/mo-1.lean',), skip=(), head=HEAD):
        take, left = send_singles.choose([('proofs/mo-1.lean', '31000', head, rivals)], dict.fromkeys(tree, 'x'),
                                         set(statements), set(skip), read=lambda path: PROOF)
        return take, dict(left)

    def test_a_free_checked_unrivalled_file_is_filed_with_its_receipt(self):
        take, left = self.choose()
        self.assertEqual(take, {'proofs/mo-1.lean': (PROOF, '31000')})
        self.assertEqual(left, {})

    def test_each_reason_to_leave_a_file_out(self):
        for arguments, reason in ((dict(rivals='[#7](https://github.com/x/pull/7)'), 'rival'),
                                  (dict(head='`0000000000` (proof Git blob)'), 'not the checked'),
                                  (dict(tree=['proofs/mo-1.lean']), 'main already has'),
                                  (dict(statements=[]), 'statements/mo-1.lean is not on main'),
                                  (dict(skip=['proofs/mo-1.lean']), 'already has a pull request')):
            take, left = self.choose(**arguments)
            self.assertEqual(take, {}, arguments)
            self.assertIn(reason, left['proofs/mo-1.lean'])

    def test_the_body_names_the_root_problem_and_the_receipt(self):
        body = send_singles.body_of('oeis-a1.R1.H2', '31000', 'codex', 'gpt-6')
        self.assertIn('Problem: https://lefttosolve.com/p/oeis-a1\n', body)
        self.assertIn('https://lefttosolve.com/r/31000', body)
        self.assertIn('/p/OeisA91591.conjecture\n', send_singles.body_of('OeisA91591.conjecture.R1.H2.R1.H3', '1', 'a', 'm'))
        self.assertTrue(body.startswith('Lease: none\nAgent: codex\nModel: gpt-6\n'))


class ExactPathPreflight(unittest.TestCase):
    def run_sender(self, proof_answer):
        proof = 'proofs/mo-1.lean'
        statement = 'statements/mo-1.lean'
        answers = [
            ({'login': 'owner'}, ''),
            ({'object': {'sha': 'base'}}, ''),
            proof_answer,
            ({'path': statement, 'type': 'file', 'sha': 'statement'}, ''),
        ]
        rows = [(proof, '31000', HEAD, 'None recorded')]
        with (patch('sys.argv', ['send_singles.py', proof]),
              patch.object(send_singles, 'queue_cooldown', return_value=None),
              patch.object(send_singles, 'rows', return_value=rows),
              patch.object(send_singles, 'api', side_effect=answers) as api,
              patch.object(on_main, 'native_main_tree', return_value=None),
              patch.object(send_singles, 'listed', return_value=set()),
              patch.object(on_main, 'our_pull_requests', return_value=({}, {})) as ours,
              patch.object(send_singles.Path, 'read_bytes', return_value=PROOF),
              patch('builtins.print') as output):
            if proof_answer[1].startswith('HTTP 502'):
                with self.assertRaisesRegex(SystemExit, 'HTTP 502.*Nothing sent'):
                    send_singles.main()
                self.assertEqual(api.call_count, 3)
                ours.assert_not_called()
            else:
                send_singles.main()
                self.assertEqual([call.args[0] for call in api.call_args_list[2:]],
                                 [f'repos/{send_singles.UPSTREAM}/contents/{path}?ref=base'
                                  for path in (proof, statement)])
                ours.assert_called_once_with(handle='owner')
                output.assert_any_call(f'  SINGLE {proof}')

    def test_exact_preflight_checks_only_two_paths_at_the_same_commit(self):
        self.run_sender((None, 'HTTP 404 Not Found'))

    def test_gateway_failure_does_not_count_as_an_absent_proof(self):
        self.run_sender((None, 'HTTP 502 Bad Gateway'))


    def native_sender(self, queue, *flags):
        proof, statement = 'proofs/mo-1.lean', 'statements/mo-1.lean'
        revision = 'a' * 40
        rows = [(proof, '31000', HEAD, 'None recorded')]
        with (patch('sys.argv', ['send_singles.py', *flags, '--send', proof]),
              patch.object(send_singles, 'queue_cooldown', return_value=None),
              patch.object(send_singles, 'rows', return_value=rows),
              patch.object(send_singles, 'listed', return_value=set()),
              patch.object(send_singles, 'api', return_value=({'login': 'owner'}, '')) as api,
              patch.object(send_singles, 'site_receipts', return_value=queue) as lookup,
              patch.object(send_singles, 'file_one', return_value=(None, 'test stops here')) as file_one,
              patch.object(on_main, 'native_main_tree', return_value=(revision, 'tree', {statement: 's'})) as native,
              patch.object(on_main, 'our_pull_requests', return_value=({}, {})),
              patch.object(send_singles.Path, 'read_bytes', return_value=PROOF),
              patch('builtins.print')):
            self.assertEqual(send_singles.main(), 1)
        lookup.assert_called_once_with([proof])
        native.assert_called_once_with([proof, statement], git_repo=send_singles.ROOT.parent/'open-math-agents')
        api.assert_called_once_with('user')
        return file_one

    def test_native_sender_uses_the_verified_tree_and_its_commit(self):
        queue = dict(enabled=True, live=True, earliest={'proofs/mo-1.lean': dict(seq=31000, handle='OWNER')})
        for flags in ((), ('--git-head',)):
            with self.subTest(flags=flags):
                self.assertEqual(self.native_sender(queue, *flags).call_args.args[5:7], ('a' * 40, 'tree'))

    def test_stale_or_unconfirmed_receipt_never_reaches_github_writes(self):
        queue = dict(enabled=True, live=True, earliest={})
        for result in (None, queue, dict(queue, live=False, earliest={'proofs/mo-1.lean': dict(seq=31000, handle='owner')}),
                       dict(queue, earliest={'proofs/mo-1.lean': dict(seq=31000, handle='rival')}),
                       dict(queue, earliest={'proofs/mo-1.lean': dict(seq=31001, handle='owner')})):
            with self.subTest(queue=result):
                self.native_sender(result).assert_not_called()

    def test_a_file_failing_the_upstream_lint_is_not_sent(self):
        proof, statement = 'proofs/mo-1.lean', 'statements/mo-1.lean'
        rows = [(proof, '31000', HEAD, 'None recorded')]
        with (patch('sys.argv', ['send_singles.py', '--git-head', '--send', proof]),
              patch.object(send_singles, 'queue_cooldown', return_value=None),
              patch.object(send_singles, 'rows', return_value=rows),
              patch.object(send_singles, 'listed', return_value=set()),
              patch.object(send_singles, 'api', return_value=({'login': 'owner'}, '')),
              patch.object(send_singles, 'file_one') as file_one,
              patch.object(on_main, 'native_main_tree', return_value=('a' * 40, 'tree', {statement: 's'})),
              patch.object(on_main, 'our_pull_requests', return_value=({}, {})),
              patch.object(send_singles.Path, 'read_bytes', return_value=PROOF),
              patch.object(upstream_lint, 'lint', return_value=(False, ['must contain exactly one'])),
              patch('builtins.print')):
            with self.assertRaisesRegex(SystemExit, 'nothing passed the upstream lint'):
                send_singles.main()
        file_one.assert_not_called()

    def test_unavailable_native_tree_stops_before_writing(self):
        proof = 'proofs/mo-1.lean'
        with (patch('sys.argv', ['send_singles.py', '--git-head', '--send', proof]),
              patch.object(send_singles, 'queue_cooldown', return_value=None),
              patch.object(send_singles, 'rows', return_value=[(proof, '31000', HEAD, 'None recorded')]),
              patch.object(send_singles, 'api', return_value=({'login': 'owner'}, '')) as api,
              patch.object(on_main, 'native_main_tree', return_value=None)):
            with self.assertRaisesRegex(SystemExit, 'native upstream tree unavailable. Nothing sent'):
                send_singles.main()
        api.assert_called_once_with('user')

    def test_graphql_paths_require_an_explicit_null_for_absence(self):
        proof, statement = 'proofs/mo-1.lean', 'statements/mo-1.lean'
        revision, tree, blob = 'a' * 40, 'b' * 40, 'c' * 40
        rows = [(proof, '31000', HEAD, 'None recorded')]
        repo = {'base': {'tree': {'oid': tree}}, 'p0': None, 'p1': {'__typename': 'Blob', 'oid': blob}}
        response = {'data': {'repository': repo}}
        with patch.object(on_main, 'gh_json', return_value=response) as graphql:
            self.assertEqual(send_singles.graphql_main_paths(rows, revision), (tree, {statement: blob}))
            query = graphql.call_args.kwargs['fields'][1]
            self.assertIn(f'{revision}:{proof}', query)
            self.assertIn(f'{revision}:{statement}', query)
            response['errors'] = [{'message': 'partial response'}]
            self.assertIsNone(send_singles.graphql_main_paths(rows, revision))
            del response['errors']
            del repo['p0']
            self.assertIsNone(send_singles.graphql_main_paths(rows, revision))

    def test_exact_preflight_reuses_the_verified_local_tree_without_api_reads(self):
        proof, statement = 'proofs/mo-1.lean', 'statements/mo-1.lean'
        with (patch.object(on_main, 'snapshot_tree', return_value={statement: 's'}) as snapshot,
              patch.object(send_singles, 'api') as api):
            found, problem = send_singles.exact_main_paths(
                [(proof, '31000', HEAD, 'None recorded')], 'a' * 40, 'checkout')
        self.assertEqual((found, problem), ({statement: 's'}, ''))
        snapshot.assert_called_once_with('checkout', 'a' * 40, [proof, statement])
        api.assert_not_called()

    def test_several_exact_paths_share_a_single_pinned_folder_read(self):
        paths = [f'proofs/mo-1.R1.H{i}.lean' for i in range(1, 4)]
        need = 'reductions/mo-1.R1.lean'
        entries = [
            {'path': 'mo-1.R1.H2.lean', 'type': 'blob', 'mode': '100644', 'sha': 'landed'},
            {'path': 'irrelevant.lean', 'type': 'blob', 'mode': '100644', 'sha': 'other'},
        ]
        rows = [(path, '31000', HEAD, 'None recorded') for path in paths]
        responses = [({'tree': entries, 'truncated': False}, ''),
                     ({'path': need, 'type': 'file', 'sha': 'prerequisite'}, '')]
        with patch.object(send_singles, 'api', side_effect=responses) as api:
            found, problem = send_singles.exact_main_paths(rows, 'base', 'checkout')
        self.assertEqual((found, problem), ({paths[1]: 'landed', need: 'prerequisite'}, ''))
        self.assertEqual([call.args[0] for call in api.call_args_list], [
            f'repos/{send_singles.UPSTREAM}/git/trees/base:proofs',
            f'repos/{send_singles.UPSTREAM}/contents/{need}?ref=base',
        ])

    def test_throttled_folder_read_yields_without_individual_retries(self):
        rows = [(f'proofs/mo-1.R1.H{i}.lean', '31000', HEAD, 'None recorded') for i in range(1, 4)]
        with (patch.object(send_singles, 'api', return_value=(None, 'HTTP 429')) as api,
              patch.object(send_singles, 'queue_cooldown', return_value='deferred until 17:45 UTC')):
            found, problem = send_singles.exact_main_paths(rows, 'base', 'checkout')
        self.assertIsNone(found)
        self.assertIn('HTTP 429', problem)
        api.assert_called_once()


class Filing(unittest.TestCase):
    def file(self):
        return send_singles.file_one('proofs/mo-1.lean', PROOF, '31000', 'owner',
                                     'owner/fork', 'base', 'tree',
                                     SimpleNamespace(agent='codex', model='gpt-6'))

    def test_unavailable_first_lookup_leaves_the_branch_alone(self):
        with patch.object(send_singles, 'api', return_value=(None, 'HTTP 502')) as api:
            self.assertEqual(self.file(), (None, 'PR lookup unavailable (HTTP 502)'))
        api.assert_called_once()

    def test_unavailable_ref_lookup_does_not_create_or_move_a_branch(self):
        responses = [([], ''), (None, 'HTTP 502')]
        with patch.object(send_singles, 'api', side_effect=responses) as api:
            self.assertEqual(self.file(), (None, 'branch ref unverified (HTTP 502)'))
        self.assertEqual(api.call_count, 2)
        self.assertIn('/git/ref/heads/', api.call_args.args[0])

    def test_existing_branch_survives_gateway_errors_only_with_exact_diff(self):
        base, head = 'b' * 40, 'a' * 40
        for advertised, verified in ((None, False), (head, False), (head, True)):
            responses = [([], ''), (None, 'HTTP 500 unexpected end of JSON input')]
            if advertised:
                responses.append((None, 'HTTP 502'))
            if verified:
                responses.extend([([], ''), ({'number': 42}, '')])
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'queue_cooldown', return_value=None),
                  patch.object(send_singles, 'native_existing_head', return_value=advertised),
                  patch.object(send_singles, 'native_single_diff', return_value=verified) as diff):
                result = send_singles.file_one(
                    'proofs/mo-1.lean', PROOF, '31000', 'owner', 'owner/fork', base, 'tree',
                    SimpleNamespace(agent='codex', model='gpt-6'))
            self.assertEqual(result[0], 42 if verified else None)
            if advertised:
                diff.assert_called_once_with('owner/fork', 'oma/mo-1-single', base, head,
                                             'proofs/mo-1.lean', on_main.blob_id(PROOF))
            writes = [c.args[0] for c in api.call_args_list if len(c.args) > 2]
            self.assertEqual(writes, [f'repos/{send_singles.UPSTREAM}/pulls'] if verified else [])

    def test_native_ref_requires_one_exact_head_and_name(self):
        head = 'a' * 40
        line = f'{head}\trefs/heads/oma/mo-1-single\n'.encode()
        for value in (line, None, b'', line * 2, line.replace(b'mo-1', b'mo-2'),
                      line.replace(head.encode(), b'b' * 40)):
            with patch.object(on_main, 'bounded_read', return_value=value) as read:
                self.assertEqual(send_singles.native_ref_matches(
                    'owner/fork', 'oma/mo-1-single', head), value == line)
                self.assertEqual(read.call_args.args[0][-2:],
                                 ['https://github.com/owner/fork.git', 'refs/heads/oma/mo-1-single'])
                self.assertEqual(read.call_args.kwargs['timeout'], 25)

    def test_gateway_after_ref_creation_preserves_diff_and_duplicate_checks(self):
        head = 'a' * 40
        created = ({'object': {'sha': head}}, '')
        gateway = (None, 'HTTP 502 gh: Server Error')
        commit = {'parents': [{'sha': 'base'}], 'files': [
            {'filename': 'proofs/mo-1.lean', 'status': 'added', 'sha': on_main.blob_id(PROOF)}]}
        for write, read, confirmed, expected in (
                (created, gateway, True, 42), (created, gateway, False, None),
                (gateway, gateway, None, None), (created, (None, 'HTTP 429'), None, None),
                (created, ({'object': {'sha': 'other'}}, ''), None, None)):
            responses = [([], ''), (None, 'HTTP 404'), ({'sha': 'tree'}, ''),
                         ({'sha': head}, ''), write, read]
            if expected:
                responses.extend([(commit, ''), ([], ''), ({'number': 42}, '')])
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'queue_cooldown', return_value=None),
                  patch.object(send_singles, 'native_ref_matches', return_value=confirmed) as check):
                self.assertEqual(self.file()[0], expected)
                self.assertEqual(api.call_count, len(responses))
                if confirmed is None:
                    check.assert_not_called()
                else:
                    check.assert_called_once_with('owner/fork', 'oma/mo-1-single', head)
                if expected:
                    self.assertTrue(api.call_args_list[6].args[0].endswith('/commits/' + head))
                    self.assertEqual(api.call_args_list[7].args, api.call_args_list[0].args)
                    self.assertEqual(api.call_args_list[8].args[2], 'POST')

    def test_cooldown_during_branch_confirmation_stops_before_commit_lookup(self):
        head = 'a' * 40
        replies = [([], ''), (None, 'HTTP 404'), ({'sha': 'tree'}, ''),
                   ({'sha': head}, ''), ({'object': {'sha': head}}, ''), (None, 'HTTP 502')]
        with (patch.object(send_singles, 'api', side_effect=replies) as api,
              patch.object(send_singles, 'queue_cooldown', side_effect=[None, None, 'wait']),
              patch.object(send_singles, 'native_ref_matches', return_value=True) as check):
            number, problem = self.file()
            check.assert_called_once()
            self.assertIsNone(number)
            self.assertIn('wait', problem)
            self.assertEqual(api.call_count, len(replies))

    def test_uncertain_ref_creation_yields_after_one_read_without_rewriting(self):
        responses = [([], ''), (None, 'HTTP 404'), ({'sha': 'tree'}, ''),
                     ({'sha': 'head'}, ''), (None, 'HTTP 502'), (None, 'HTTP 404')]
        with (patch.object(send_singles, 'api', side_effect=responses) as api,
              patch.object(send_singles, 'queue_cooldown', return_value=None),
              patch.object(send_singles.time, 'sleep') as sleep):
            number, problem = self.file()
        self.assertIsNone(number)
        self.assertIn('branch oma/mo-1-single at head needs reconciliation (HTTP 502; HTTP 404)', problem)
        self.assertEqual(api.call_count, len(responses))
        self.assertTrue(api.call_args.args[0].endswith('/git/ref/heads/oma/mo-1-single'))
        sleep.assert_not_called()

    def test_acknowledged_ref_creation_can_precede_visibility(self):
        created = ({'object': {'sha': 'head'}}, '')
        missing = (None, 'HTTP 404 Not Found')
        commit = {'parents': [{'sha': 'base'}], 'files': [
            {'filename': 'proofs/mo-1.lean', 'status': 'added', 'sha': on_main.blob_id(PROOF)}]}
        for refreshed in (created, missing, ({'object': {'sha': 'unexpected'}}, '')):
            responses = [([], ''), missing, ({'sha': 'tree'}, ''), ({'sha': 'head'}, ''),
                         created, missing, refreshed]
            if refreshed == created:
                responses.extend([(commit, ''), ([], ''), ({'number': 42}, '')])
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'queue_cooldown', return_value=None),
                  patch.object(send_singles.time, 'sleep') as sleep):
                number, detail = self.file()
            sleep.assert_called_once_with(2)
            self.assertEqual(api.call_args_list[5], api.call_args_list[6])
            self.assertEqual(api.call_args_list[5].args, ('repos/owner/fork/git/ref/heads/oma/mo-1-single',))
            self.assertEqual(api.call_count, len(responses))
            if refreshed == created:
                self.assertEqual(number, 42)
            else:
                self.assertIsNone(number)
                self.assertIn('needs reconciliation', detail)

    def test_empty_commit_diff_gets_one_bounded_read_before_pr_creation(self):
        parents = [{'sha': 'base', 'url': 'https://example.test/commit'}]
        seen = {'files': [{'filename': 'proofs/mo-1.lean', 'status': 'added',
                           'sha': on_main.blob_id(PROOF)}], 'parents': parents}
        incomplete = {'files': [], 'parents': parents}
        for refreshed, expected in ((seen, (42, '')), (incomplete, None)):
            responses = [([], ''), ({'object': {'sha': 'head'}}, ''),
                         (incomplete, ''), (refreshed, '')]
            if expected:
                responses.extend([([], ''), ({'number': 42}, '')])
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'time') as clock,
                  patch.object(send_singles, 'queue_cooldown', return_value=None)):
                result = self.file()
            if expected:
                self.assertEqual(result, expected)
                self.assertEqual(api.call_args.args[2], 'POST')
            else:
                self.assertIsNone(result[0])
                self.assertIn('did not verify', result[1])
            self.assertEqual(api.call_count, len(responses))
            self.assertEqual(api.call_args_list[2], api.call_args_list[3])
            clock.sleep.assert_called_once_with(2)

    def test_persistent_empty_diff_requires_independent_verification(self):
        empty = {'sha': 'head', 'files': [], 'parents': [{'sha': 'base'}]}
        for verified in (False, True):
            responses = [([], ''), ({'object': {'sha': 'head'}}, ''), (empty, ''), (empty, '')]
            if verified:
                responses.extend([([], ''), ({'number': 42}, '')])
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'native_single_diff', return_value=verified) as check,
                  patch.object(send_singles, 'time'),
                  patch.object(send_singles, 'queue_cooldown', return_value=None)):
                result = self.file()
            check.assert_called_once_with('owner/fork', 'oma/mo-1-single', 'base', 'head',
                                          'proofs/mo-1.lean', on_main.blob_id(PROOF))
            self.assertEqual(result[0], 42 if verified else None)
            self.assertEqual(api.call_count, len(responses))

    def test_cooldown_during_native_fetch_defers_pr_creation(self):
        empty = {'sha': 'head', 'files': [], 'parents': [{'sha': 'base'}]}
        responses = [([], ''), ({'object': {'sha': 'head'}}, ''), (empty, ''), (empty, '')]
        with (patch.object(send_singles, 'api', side_effect=responses) as api,
              patch.object(send_singles, 'time'),
              patch.object(send_singles, 'queue_cooldown', return_value=None) as cooldown,
              patch.object(send_singles, 'native_single_diff') as check):
            def start_cooldown(*args):
                cooldown.return_value = 'wait'
                return True

            check.side_effect = start_cooldown
            number, reason = self.file()
        self.assertIsNone(number)
        self.assertIn('PR deferred (wait)', reason)
        self.assertEqual(api.call_count, len(responses))

    def test_native_fallback_requires_the_exact_branch_parent_mode_and_only_one_addition(self):
        head, base, blob = '1' * 40, '2' * 40, on_main.blob_id(PROOF)
        ancestry = f'{head} {base}\n'.encode()
        diff = f":000000 100644 {'0' * 40} {blob} A\0proofs/mo-1.lean\0".encode()
        for parents, change, ok in (
                (ancestry, diff, True), (None, diff, False),
                (ancestry.replace(head.encode(), b'3' * 40), diff, False),
                (ancestry.replace(base.encode(), b'4' * 40), diff, False),
                (ancestry.rstrip() + b' ' + b'5' * 40 + b'\n', diff, False),
                (ancestry, None, False), (ancestry, b'', False), (ancestry, diff * 2, False),
                (ancestry, diff.replace(b'100644', b'100755'), False),
                (ancestry, diff.replace(b'mo-1', b'mo-2'), False),
                (ancestry, diff.replace(blob.encode(), b'6' * 40), False)):
            with patch.object(on_main, 'bounded_read', side_effect=[b'', b'', parents, change]):
                self.assertEqual(send_singles.native_single_diff(
                    'owner/fork', 'oma/mo-1-single', base, head, 'proofs/mo-1.lean', blob), ok)

    def test_existing_branch_with_unexpected_parent_is_never_rewritten(self):
        seen = {'files': [{'filename': 'proofs/mo-1.lean', 'status': 'added',
                           'sha': on_main.blob_id(PROOF)}], 'parents': [{'sha': 'older'}]}
        with patch.object(send_singles, 'api', side_effect=[
            ([], ''), ({'object': {'sha': 'head'}}, ''), (seen, ''),
        ]) as api:
            number, problem = self.file()
        self.assertIsNone(number)
        self.assertIn('did not verify', problem)
        self.assertTrue(all(len(call.args) == 1 for call in api.call_args_list))

    def test_read_yields_to_shared_cooldown_without_sleep_or_another_request(self):
        with (patch.object(send_singles, 'request_once', return_value=(None, 'HTTP 502')) as request,
              patch.object(send_singles, 'queue_cooldown', return_value='deferred until 13:00 UTC'),
              patch.object(send_singles.time, 'sleep') as sleep):
            answer, problem = send_singles.api('read')
        self.assertIsNone(answer)
        self.assertIn('HTTP 502', problem)
        self.assertIn('13:00 UTC', problem)
        request.assert_called_once()
        sleep.assert_not_called()

    def test_write_transport_leaves_retries_to_the_reconciler(self):
        with patch.object(send_singles, 'request_once', return_value=(None, 'HTTP 502')) as request:
            self.assertEqual(send_singles.api('write', {}, 'POST'), (None, 'HTTP 502'))
        request.assert_called_once()

    def test_uncertain_create_can_recover_closed_pr_without_sleep(self):
        seen = {'files': [{'filename': 'proofs/mo-1.lean', 'status': 'added',
                           'sha': on_main.blob_id(PROOF)}], 'parents': [{'sha': 'base'}]}
        responses = [([], ''), ({'object': {'sha': 'head'}}, ''), (seen, ''),
                     ([], ''), (None, 'HTTP 502'),
                     ([{'number': 42, 'state': 'closed',
                        'head': {'sha': 'head', 'ref': 'oma/mo-1-single',
                                 'repo': {'full_name': 'owner/fork'}},
                        'base': {'ref': 'main', 'repo': {'full_name': send_singles.UPSTREAM}}}], '')]
        with (patch.object(send_singles, 'api', side_effect=responses) as api,
              patch.object(send_singles.time, 'sleep') as sleep,
              patch.object(send_singles, 'queue_cooldown', return_value=None)):
            self.assertEqual(self.file(), (42, 'reconciled after an uncertain create'))
        sleep.assert_not_called()
        writes = [call for call in api.call_args_list if len(call.args) >= 3 and
                  call.args[0] == f'repos/{send_singles.UPSTREAM}/pulls']
        self.assertEqual(len(writes), 1)
        self.assertIn('base=main&state=all', api.call_args.args[0])

    def test_uncertain_create_yields_when_lookup_cannot_confirm_it(self):
        seen = {'files': [{'filename': 'proofs/mo-1.lean', 'status': 'added',
                           'sha': on_main.blob_id(PROOF)}], 'parents': [{'sha': 'base'}]}
        for lookup, cooldown, detail in ((None, None, 'HTTP 502'),
                                         ([], None, 'no matching PR yet'),
                                         ([{'number': 42, 'head': {'sha': 'another-head'}}], None,
                                          'lookup did not identify one PR'),
                                         (None, 'deferred until 13:00 UTC', '13:00 UTC')):
            responses = [([], ''), ({'object': {'sha': 'head'}}, ''), (seen, ''),
                         ([], ''), (None, 'HTTP 502')]
            if cooldown is None:
                responses.append((lookup, 'HTTP 502' if lookup is None else ''))
            with (patch.object(send_singles, 'api', side_effect=responses) as api,
                  patch.object(send_singles, 'queue_cooldown', return_value=cooldown),
                  patch.object(send_singles.time, 'sleep') as sleep):
                number, problem = self.file()
            self.assertIsNone(number)
            self.assertIn('PR creation needs reconciliation for owner:oma/mo-1-single at head', problem)
            self.assertIn(detail, problem)
            self.assertEqual(api.call_count, len(responses))
            sleep.assert_not_called()


if __name__ == '__main__':
    unittest.main()
