"""Generate one A381616 child proof using the short composite replay."""

import argparse
import re
from pathlib import Path

from generate_checkpoints import (
    bounded_deadlines,
    encode_prime_gaps,
    encode_prefix_marks,
    factor_table,
    generate_history_index,
    generate_prefix_check,
    generate_prime_table,
    snapshot_tree,
    witness_rows,
)
from short_replay import short_snapshot_at

LIMIT = 12110
NUMERIC_DEPTH = 16
SHORT_DEPTH = 13
PRIME_CHUNK = 1024
INDEX_CHUNK = 128
REPLAY_CHUNK = 50
OPTIONS = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
SOURCE = Path(__file__).parent


def generate_saved_state(start, prime_bound, snapshot, incoming_deltas):
    history, queues, last, _ = snapshot
    divisors = factor_table(prime_bound)
    remaining = [p for p in range(max(history) + 1, prime_bound + 1) if divisors[p] == p]
    yield from generate_history_index(NUMERIC_DEPTH, LIMIT, start, INDEX_CHUNK, short_cap=LIMIT)
    for template in ('short_replay.lean.in', 'packed.lean.in', 'packed_short_replay.lean.in'):
        yield (SOURCE / template).read_text()
    yield from generate_prime_table(prime_bound, PRIME_CHUNK)
    yield from generate_prefix_check(NUMERIC_DEPTH, LIMIT, start, PRIME_CHUNK, indexed=True,
                                     deltas=incoming_deltas, reuse_pool=True,
                                     remaining_primes=encode_prime_gaps(remaining, max(history)))
    trees = ', '.join(snapshot_tree(bounded_deadlines(tree, start, LIMIT), SHORT_DEPTH, 7,
                                   True, (start, LIMIT)) for tree in queues)
    last_tree = snapshot_tree(last, SHORT_DEPTH + 1, 7, True)
    yield f"""
{OPTIONS}def startPackedQueues : PackedLaneTrees := ⟨{trees}⟩
{OPTIONS}def startPackedLast : PackedDeadlineTree := {last_tree}
def startQueues := startPackedQueues.expand
def startLast := startPackedLast.expand
def startPacked : PackedShortReplayState :=
  ⟨[], startPackedQueues, startPackedLast, prefixRemainingPrimes⟩
def startState : ShortReplayState := startPacked.expand indexedPrefix

{OPTIONS}theorem startLastEq : startLast = verifiedIndex.lastPositions := by decide +kernel

{OPTIONS}theorem startPool : PrimePool {prime_bound} indexedPrefix prefixRemainingPrimes := by
  have pool := verifyPrefix_remaining verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefixExact
  simpa only [proposedTerms0, List.reverse_reverse] using pool

{OPTIONS}theorem startGuard (lane : ResidueLane) : (startQueues.get lane).checkLeaves
    (fun i d => checkSavedDeadline (shortHistory {LIMIT} indexedPrefix).length
      (verifiedIndex.usedShort {SHORT_DEPTH + 1} {LIMIT}) (lastAt {SHORT_DEPTH + 1} startLast)
      Nat.primeFactorsList (lane.value i) d) {SHORT_DEPTH} 0 = true := by
  cases lane <;> decide +kernel

{OPTIONS}theorem startProtected : savedQueuesProtected {SHORT_DEPTH} {LIMIT}
    (shortHistory {LIMIT} indexedPrefix) startQueues = true := by
  decide +kernel

{OPTIONS}theorem startPositive : ∀ a ∈ indexedPrefix, 0 < a := by
  have check : indexedPrefix.all (fun a => decide (0 < a)) = true := by decide +kernel
  exact fun a h => of_decide_eq_true (List.all_eq_true.mp check a h)

theorem startLarge (a : ℕ) (member : a ∈ indexedPrefix) (above : {LIMIT} < a) : a.Prime := by
  have trace : PrefixTrace (fun i => prefixTable.lookup i) {start} indexedPrefix := by
    simpa only [proposedTerms0, List.reverse_reverse] using prefixTrace
  have markBound (i m : ℕ) (mark : prefixTable.lookup i = some m) : m ≤ {LIMIT} := by
    obtain ⟨earlier, later, eq, _⟩ := List.lookup_eq_some_iff.mp mark
    have mem : (i, m) ∈ prefixTable := by rw [eq]; simp
    have checked : prefixTable.all (fun e => decide (e.2 ≤ {LIMIT})) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  exact trace.large_prime markBound a member above

{OPTIONS}theorem startSound (profile : PrefixProfile (fun i => packedTable.lookup i) {start}) :
    startState.Sound {SHORT_DEPTH} {LIMIT} {prime_bound} {start} := by
  have eq : indexedPrefix = build {start} := by
    symm
    simpa only [proposedTerms0, List.reverse_reverse] using fromPackedProfile profile
  exact ShortReplayState.sound_of_saved_short eq (by decide) (by decide) startPositive startLarge
    startPool verifiedIndex_eq startLastEq startGuard startProtected
"""


def generate_handover(start, stop, old_mark_count, outgoing_deltas):
    yield '\nnamespace NextProfile\n'
    yield from generate_prefix_check(NUMERIC_DEPTH, LIMIT, stop, PRIME_CHUNK,
                                     deltas=outgoing_deltas, reuse_pool=True)
    yield f"""
end NextProfile

{OPTIONS}theorem prefixHandover (known : PrefixProfile (fun i => NextProfile.packedTable.lookup i) {start}) :
    PrefixProfile (fun i => packedTable.lookup i) {start} := by
  have split : NextProfile.packedTable =
      packedTable ++ NextProfile.packedTable.drop {old_mark_count} := by decide +kernel
  have checked : (NextProfile.packedTable.drop {old_mark_count}).all
      (fun p => decide ({start} < p.1)) = true := by decide +kernel
  intro i hi upper
  have absent : (NextProfile.packedTable.drop {old_mark_count}).lookup i = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have later := of_decide_eq_true (List.all_eq_true.mp checked p hp)
    simpa using (show i ≠ p.1 by omega)
  have lookup : NextProfile.packedTable.lookup i = packedTable.lookup i := by
    rw [split, List.lookup_append, absent]
    cases packedTable.lookup i <;> rfl
  have value := known i hi upper
  dsimp only at value ⊢
  rw [lookup] at value
  exact value
"""


def generate_segment(start, stop, module, incoming_deltas, outgoing_deltas, chunk):
    prime_ceiling = 1 << (NUMERIC_DEPTH + 1)
    history, _, _, end = short_snapshot_at(SHORT_DEPTH, LIMIT, stop, prime_ceiling)
    divisors = factor_table(prime_ceiling)
    prime_bound = next(p for p in range(max(history) + 1, len(divisors)) if divisors[p] == p)
    saved = short_snapshot_at(SHORT_DEPTH, LIMIT, start, prime_bound)
    check_history, _, _, check_end = short_snapshot_at(SHORT_DEPTH, LIMIT, stop, prime_bound)
    if (history, end) != (check_history, check_end):
        raise ValueError('the bounded prime pool changes the replay')
    if saved[0] != history[:start]:
        raise ValueError('saved history differs from the replay')
    _, _, _, begin = saved
    terminal = stop == LIMIT
    imported = f'OMAReductions.{module}'
    yield (SOURCE / 'scheduler.lean.in').read_text().replace(
        'import OMAStatements.S_oeis_a381616', f'import {imported}', 1)
    yield from generate_saved_state(start, prime_bound, saved, incoming_deltas)
    if not terminal:
        old_marks, _ = encode_prefix_marks(saved[0])
        yield from generate_handover(start, stop, len(old_marks), outgoing_deltas)

    table = 'packedTable' if terminal else 'NextProfile.packedTable'
    profile = f'PrefixProfile (fun i => {table}.lookup i) {start}'
    assumption = 'known' if terminal else '(prefixHandover known)'
    yield f"""
def rangeState0 : ℕ × PackedShortReplayState := ({start}, startPacked)
theorem rangeSound0 (known : {profile}) :
    (rangeState0.2.expand indexedPrefix).Sound {SHORT_DEPTH} {LIMIT} {prime_bound} rangeState0.1 :=
  startSound {assumption}
"""
    for step, offset in enumerate(range(begin, end, chunk), 1):
        steps = min(chunk, end - offset)
        yield f"""
{OPTIONS}def rangeCheckpoint{step} : ComputedPackedShortCheckpoint {SHORT_DEPTH} {LIMIT} {steps}
    rangeState{step - 1} := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState{step} : ℕ × PackedShortReplayState := rangeCheckpoint{step}.val
theorem rangeSound{step} (known : {profile}) :
    (rangeState{step}.2.expand indexedPrefix).Sound {SHORT_DEPTH} {LIMIT} {prime_bound} rangeState{step}.1 :=
  rangeCheckpoint{step}.sound (by decide) (rangeSound{step - 1} known)
"""
    yield f"""
def rangeEnd := rangeState{step}
{OPTIONS}theorem rangeEndIndex : rangeEnd.1 = {stop} := rfl
theorem rangeEndCorrect (known : {profile}) :
    (rangeEnd.2.expand indexedPrefix).history = build {stop} := rangeEndIndex ▸ (rangeSound{step} known).1
"""
    if not terminal:
        yield f"""
{OPTIONS}theorem rangeEndHistory : (rangeEnd.2.expand indexedPrefix).history = NextProfile.proposedTerms0.reverse := by
  decide +kernel
theorem rangeEndProfile (known : {profile}) :
    PrefixProfile (fun i => NextProfile.packedTable.lookup i) {stop} := by
  rw [NextProfile.marksEq]
  exact NextProfile.prefixTrace.profile ((rangeEndCorrect known).symm.trans rangeEndHistory)
"""

    rows = [(length, at) for length, at, _ in witness_rows() if start < at + length <= stop]
    for length, at in rows:
        last = at + length
        window = ', '.join(map(str, reversed(history[max(0, last - length - 2):last])))
        yield f"""
{OPTIONS}theorem rangeRun{length} (known : {profile}) : IsRunStart {length} {at} := by
  apply sliceRun_sound (window := [{window}]) (rangeEndCorrect known)
    (by decide) (by decide) (by decide) (by rfl)
  decide +kernel
"""
    obligation = 'H2' if terminal else 'H1'
    yield f"""
{OPTIONS}theorem OMA.solution : OMA.{module}.{obligation} := by
"""
    if terminal:
        yield '  intro known n hn\n'
    else:
        yield '  intro known\n  refine ⟨rangeEndProfile known, ?_⟩\n  intro n hn\n'
    if not rows:
        yield '  exact hn.elim\n'
    elif len(rows) == 1:
        yield '  subst n\n'
        length, at = rows[0]
        yield f'  exact ⟨{at}, by decide, rangeRun{length} known⟩\n'
    else:
        yield '  rcases hn with ' + ' | '.join('rfl' for _ in rows) + '\n'
        for length, at in rows:
            yield f'  · exact ⟨{at}, by decide, rangeRun{length} known⟩\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    parser.add_argument('reduction', help='draft reduction ID housing the child obligation')
    parser.add_argument('output', type=Path)
    parser.add_argument('--incoming-deltas', action='store_true')
    parser.add_argument('--outgoing-deltas', action='store_true')
    parser.add_argument('--chunk', type=int, default=REPLAY_CHUNK)
    args = parser.parse_args()
    if not (1 <= args.start < args.stop <= LIMIT and args.chunk > 0):
        parser.error('require 1 <= start < stop <= 12110 and a positive chunk size')
    if not re.fullmatch(r'oeis-a381616\.R1\.H1\.R1(?:\.H2\.R1)*', args.reduction):
        parser.error('expected an A381616 prefix reduction ID')
    module = 'R_' + re.sub(r'[.-]', '_', args.reduction)
    args.output.write_text(''.join(generate_segment(args.start, args.stop, module,
                                                   args.incoming_deltas, args.outgoing_deltas, args.chunk)))
