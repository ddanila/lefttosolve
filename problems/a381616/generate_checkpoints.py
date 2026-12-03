"""Generate concrete A381616 replay checkpoints and kernel equality obligations."""
import argparse
import base64
import json
import re
from dataclasses import dataclass
from math import isqrt
from pathlib import Path


@dataclass(frozen=True, eq=False, slots=True)
class Tree:
    least: int = 0
    left: 'Tree | None' = None
    right: 'Tree | None' = None

    def write(self, width, index, value):
        if width == 1:
            return Tree(value)
        half = width // 2
        left = self if self.left is None else self.left
        right = self if self.right is None else self.right
        if index < half:
            left = left.write(half, index, value)
        else:
            right = right.write(half, index - half, value)
        return Tree(min(left.least, right.least), left, right)

    def first(self, width, time):
        if self.left is None:
            return 0 if self.least <= time else width
        half = width // 2
        if self.left.least <= time:
            return self.left.first(half, time)
        return half + self.right.first(half, time)

class TreeDeclarations:
    """Name shared subtrees while keeping small subtrees inline."""

    def __init__(self):
        self.names = {}

    def reference(self, tree, depth, declarations):
        if tree.left is None:
            return f'(.uniform {tree.least})'
        if tree in self.names:
            return self.names[tree]

        left = self.reference(tree.left, depth - 1, declarations)
        right = self.reference(tree.right, depth - 1, declarations)
        expression = f'.split {tree.least} {left} {right}'
        if depth <= 2:
            return f'({expression})'
        name = f'tree{len(self.names)}'
        self.names[tree] = name
        declarations.append(f'def {name} : DeadlineTree := {expression}\n')
        return name


def factor_table(width):
    divisor = list(range(width + 1))
    for p in range(2, isqrt(width) + 1):
        if divisor[p] == p:
            for m in range(p * p, width + 1, p):
                if divisor[m] == m:
                    divisor[m] = p
    return divisor


def replay_checkpoints(depth, limit, chunk, count):
    width = 1 << depth
    divisors = factor_table(width)
    position = [0] * (width + 1)
    deadlines = last = Tree()
    history = []
    for checkpoint in range(1, count + 1):
        old_index = len(history)
        deadline_changes = {}
        position_changes = {}
        for _ in range(chunk):
            index = deadlines.first(width, len(history))
            if len(history) == limit or index == width:
                break
            value = index + 1
            rest, factors = value, []
            while rest > 1:
                p = divisors[rest]
                factors.append(p)
                rest //= p
            blocker = next((p for p in factors
                            if position[p] and len(history) < position[p] + value), None)
            if blocker is not None:
                deadline = position[blocker] + value
                deadlines = deadlines.write(width, index, deadline)
                deadline_changes[index] = deadline
                continue
            history.append(value)
            deadlines = deadlines.write(width, index, limit)
            deadline_changes[index] = limit
            for p in factors:
                position[p] = len(history)
                last = last.write(width, p - 1, len(history))
                position_changes[p - 1] = len(history)
        yield checkpoint, old_index, history[old_index:], deadlines, last, deadline_changes, position_changes
        if len(history) == limit or not deadline_changes:
            break


def generate(depth, limit, chunk, count):
    trees = TreeDeclarations()
    yield f'''open A381616Certificate
def history0 : List ℕ := []
def state0 := ReplayState.initial
theorem sound0 : state0.Sound {depth} {limit} 0 := initial_sound _ _
'''
    for checkpoint, old_index, additions, deadlines, last, _, _ in replay_checkpoints(depth, limit, chunk, count):
        new_index = old_index + len(additions)
        declarations = []
        deadlines_ref = trees.reference(deadlines, depth, declarations)
        last_ref = trees.reference(last, depth, declarations)
        yield from declarations
        history_expr = ' :: '.join([*(str(value) for value in reversed(additions)), f'history{checkpoint - 1}'])
        yield f'''
def history{checkpoint} : List ℕ := {history_expr}
def state{checkpoint} : ReplayState :=
  ⟨history{checkpoint}, {deadlines_ref}, {last_ref}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem transition{checkpoint} :
    state{checkpoint - 1}.run {depth} {limit} Nat.primeFactorsList {chunk} {old_index}
      = ({new_index}, state{checkpoint}) := by decide +kernel
theorem sound{checkpoint} : state{checkpoint}.Sound {depth} {limit} {new_index} :=
  ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm)
    sound{checkpoint - 1} transition{checkpoint}
'''
        if new_index == limit:
            break


def lane_checkpoint_terms(depth, limit, chunk, count, capture=False):
    """Simulate the residue queues and report the terms added per checkpoint."""
    width = 1 << depth
    divisors = factor_table(2 * width)
    last = [0] * (2 * width + 1)
    queues = [Tree(), Tree(), Tree()]
    last_tree = Tree()
    lanes = ((2, lambda i: 2 * (i + 1)), (3, lambda i: 6 * i + 3),
             (0, lambda i: 3 * i + i % 2 + 1))
    tick = 0
    for checkpoint in range(1, count + 1):
        terms = []
        start = tick
        for _ in range(chunk):
            if tick == limit:
                break
            candidates = []
            for lane, (prime, value_at) in enumerate(lanes):
                index = queues[lane].first(width, tick)
                value = value_at(index)
                if index < width and value <= 2 * width and (not last[prime] or last[prime] + value <= tick):
                    candidates.append((value, lane, index))
            if not candidates:
                return
            value, lane, index = min(candidates)
            rest, factors = value, []
            while rest > 1:
                prime = divisors[rest]
                factors.append(prime)
                if last[prime] and tick < last[prime] + value:
                    queues[lane] = queues[lane].write(width, index, last[prime] + value)
                    break
                rest //= prime
            else:
                tick += 1
                terms.append(value)
                queues[lane] = queues[lane].write(width, index, limit)
                for prime in factors:
                    last[prime] = tick
                    if capture:
                        last_tree = last_tree.write(2 * width, prime - 1, tick)
        yield checkpoint, start, terms, tuple(queues), last_tree
        if tick == limit:
            break


def occupied_leaves(tree, depth, offset=0):
    if tree.left is None:
        if tree.least:
            if depth != 0:
                raise ValueError('snapshot has a nonzero uniform subtree')
            yield offset, tree.least
    else:
        yield from occupied_leaves(tree.left, depth - 1, offset)
        yield from occupied_leaves(tree.right, depth - 1, offset + (1 << (depth - 1)))


def bounded_deadlines(tree, offset, limit):
    """Discard expired deadlines and cap the rest at the replay horizon."""
    if tree.left is None:
        if tree.least >= limit:
            return Tree(limit)
        return Tree(tree.least if tree.least > offset else 0)
    left = bounded_deadlines(tree.left, offset, limit)
    right = bounded_deadlines(tree.right, offset, limit)
    if left.left is None and right.left is None and left.least == right.least == 0:
        return Tree()
    return Tree(min(left.least, right.least), left, right)


def snapshot_tree(tree, depth, block_depth, packed_runtime=False, bounds=None):
    if tree.left is None:
        uniform = f'(.uniform {tree.least})'
        return f'(.plain {uniform})' if packed_runtime else uniform
    if depth <= block_depth:
        offset, limit = bounds if bounds is not None else (0, 0)
        bits = max(1, (limit - offset).bit_length()) if bounds is not None else 18
        mask = saturated = word = rank = 0
        for index, value in occupied_leaves(tree, depth):
            mask |= 1 << index
            if bounds is not None and value == limit:
                saturated |= 1 << index
            else:
                digit = value - offset
                if not 0 < digit < 1 << bits:
                    raise ValueError('snapshot deadline exceeds its digit field')
                word |= digit << (bits * rank)
                rank += 1
        mask_width = 1 << depth
        if bounds is not None:
            packed = (word << (2 * mask_width)) | (saturated << mask_width) | mask
            encoded = f'(.bounded {depth} {packed:#x} {offset} {limit} {1 << bits})'
        else:
            packed = (word << mask_width) | mask
            if not packed_runtime:
                return f'(DeadlineTree.snapshotBlock {depth} {packed:#x})'
            encoded = f'(.absolute {depth} {packed:#x})'
        return f'(.block {encoded} {tree.least} (by decide +kernel))'
    left = snapshot_tree(tree.left, depth - 1, block_depth, packed_runtime, bounds)
    right = snapshot_tree(tree.right, depth - 1, block_depth, packed_runtime, bounds)
    return f'(.split {tree.least} {left} {right})'


def snapshot_at(depth, limit, target):
    history = []
    queues, last = (Tree(), Tree(), Tree()), Tree()
    action = 0
    if target:
        # At a fixed clock each candidate can be considered at most once.
        fuel = target * ((1 << (depth + 1)) + 1)
        for action, _, terms, queues, last in lane_checkpoint_terms(depth, limit, 1, fuel, capture=True):
            history.extend(terms)
            if len(history) == target:
                break
        else:
            raise ValueError(f'replay stopped at term {len(history)} before snapshot {target}')
    return history, queues, last, action


def generate_snapshot(depth, limit, target, block_depth, packed_runtime=False):
    history, queues, last, action = snapshot_at(depth, limit, target)
    yield '\nopen A381616Certificate\n'
    prior = '[]'
    for k, start in enumerate(range(0, len(history), 128)):
        terms = ' :: '.join(map(str, reversed(history[start:start + 128])))
        yield f'def snapshotHistory{k} : List ℕ := {terms} :: {prior}\n'
        prior = f'snapshotHistory{k}'
    roots = ', '.join(snapshot_tree(tree, depth, block_depth, packed_runtime) for tree in queues)
    last_tree = snapshot_tree(last, depth + 1, block_depth, packed_runtime)
    if packed_runtime:
        options = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
        yield options + f'def snapshotQueues : PackedLaneTrees := ⟨{roots}⟩\n'
        yield options + f'def snapshotLast : PackedDeadlineTree := {last_tree}\n'
        yield f'def snapshot : PackedLaneState := ⟨{prior}, snapshotQueues, snapshotLast⟩\n'
    else:
        yield f'def snapshotQueues : LaneTrees := ⟨{roots}⟩\n'
        yield f'def snapshotLast : DeadlineTree := {last_tree}\n'
        yield f'def snapshot : LaneReplayState := ⟨{prior}, snapshotQueues, snapshotLast⟩\n'
    yield f'def snapshotIndex : ℕ := {target}\ndef snapshotFuel : ℕ := {action}\n'


def encode_prefix_marks(history, deltas=False):
    divisors = factor_table(max(history))
    marks = [(i, m) for i, m in enumerate(history, 1) if m == 1 or divisors[m] != m]
    if deltas:
        previous = 0
        fields = []
        for position, value in marks:
            fields.append((position - previous, value))
            previous = position
    else:
        fields = marks
    pos_bits = max(i for i, _ in fields).bit_length()
    value_bits = max(m for _, m in marks).bit_length()
    bits = pos_bits + value_bits
    packed = sum((i | (m << pos_bits)) << (bits * k) for k, (i, m) in enumerate(fields))
    if deltas:
        expression = f"""  let data : ℕ := {packed:#x}
  ((List.range {len(marks)}).foldl (fun (acc : ℕ × List (ℕ × ℕ)) k =>
    let word := data / (2 ^ ({bits} * k))
    let i := acc.1 + word % {2**pos_bits}
    (i, (i, word / {2**pos_bits} % {2**value_bits}) :: acc.2)) (0, [])).2.reverse
"""
        return marks, expression
    expression = f"""  let data : ℕ := {packed:#x}
  (List.range {len(marks)}).map fun k =>
    let word := data / (2 ^ ({bits} * k))
    (word % {2**pos_bits}, word / {2**pos_bits} % {2**value_bits})
"""
    return marks, expression


def generate_prefix_reduction(depth, limit, split):
    """State the prefix by its nonprime positions, leaving prime reconstruction to the proof."""
    history, _, _, _ = snapshot_at(depth, limit, split)
    _, expression = encode_prefix_marks(history)
    first, rest = expression.split('\n', 1)
    prefix = first + '\n  let pairs := ' + rest.lstrip()
    known = f"""(∀ i : ℕ, 1 ≤ i → i ≤ {split} → match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime)"""
    late = [length for length, start, _ in witness_rows() if start + length > split]
    if not 0 < len(late) < len(witness_rows()):
        raise ValueError('the split must leave both early and late witnesses')
    excludes = ' → '.join(f'n ≠ {length}' for length in late)
    cases = ' ∨ '.join(f'n = {length}' for length in late)
    arguments = []
    for i in range(len(late)):
        injection = 'he' if i == len(late) - 1 else 'Or.inl he'
        for _ in range(i):
            injection = f'Or.inr ({injection})'
        arguments.append(f'(fun he => h ({injection}))')
    yield f"""import OMAReductions.R_oeis_a381616_R1

namespace OMA.R_oeis_a381616_R1_H1_R1

open OMA.S_oeis_a381616

def H1 : Prop :=
{prefix}  {known} ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 43 → {excludes} →
    ∃ j, 1 ≤ j ∧ IsRunStart n j

def H2 : Prop :=
{prefix}  {known} →
  ∀ n : ℕ, {cases} → ∃ j, 1 ≤ j ∧ IsRunStart n j

theorem main : H1 → H2 → OMA.R_oeis_a381616_R1.H1 := by
  intro boundary late n hn hmax
  by_cases h : {cases}
  · exact late boundary.1 n h
  · exact boundary.2 n hn hmax
      {' '.join(arguments)}

end OMA.R_oeis_a381616_R1_H1_R1
"""




def generate_next_prefix_reduction(depth, limit, old, new, parent, deltas=False, parent_deltas=False):
    """Split the preceding prefix reduction's continuation at a later boundary."""
    old_history, *_ = snapshot_at(depth, limit, old)
    new_history, *_ = snapshot_at(depth, limit, new)
    old_marks, old_expr = encode_prefix_marks(old_history, parent_deltas)
    _, new_expr = encode_prefix_marks(new_history, deltas)
    middle = [length for length, start, _ in witness_rows() if old < start + length <= new]
    late = [length for length, start, _ in witness_rows() if start + length > new]
    if not late:
        raise ValueError('the split must leave at least one late witness')
    parent_name = "R_" + parent.replace("-", "_").replace(".", "_")
    reduction_name = parent_name + "_H2_R1"

    def disj(lengths):
        return ' ∨ '.join(f'n = {length}' for length in lengths) or 'False'

    def let_pairs(expr, name):
        value = '\n'.join('  ' + line for line in expr.splitlines())
        return f'  let {name} : List (ℕ × ℕ) :=\n{value}\n'

    profile = """  let profile := fun stop => ∀ i : ℕ, 1 ≤ i → i ≤ stop →
    match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime
"""
    yield f"""import OMAReductions.{parent_name}

namespace OMA.{reduction_name}

open OMA.S_oeis_a381616

def H1 : Prop :=
{let_pairs(new_expr, 'pairs')}{profile}  profile {old} → profile {new} ∧
    ∀ n : ℕ, {disj(middle)} → ∃ j, 1 ≤ j ∧ IsRunStart n j

def H2 : Prop :=
{let_pairs(new_expr, 'pairs')}{profile}  profile {new} →
    ∀ n : ℕ, {disj(late)} → ∃ j, 1 ≤ j ∧ IsRunStart n j

theorem main : H1 → H2 → OMA.{parent_name}.H2 := by
  intro step tail known n hn
{let_pairs(old_expr, 'oldPairs')}{let_pairs(new_expr, 'newPairs')}  have split : newPairs = oldPairs ++ newPairs.drop {len(old_marks)} := by decide +kernel
  have check : (newPairs.drop {len(old_marks)}).all (fun p => decide ({old} < p.1)) = true := by
    decide +kernel
  have lookup (i : ℕ) (upper : i ≤ {old}) : newPairs.lookup i = oldPairs.lookup i := by
    have absent : (newPairs.drop {len(old_marks)}).lookup i = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      have later := of_decide_eq_true (List.all_eq_true.mp check p hp)
      simpa using (show i ≠ p.1 by omega)
    rw [split, List.lookup_append, absent]
    cases oldPairs.lookup i <;> rfl
  have previous : ∀ i : ℕ, 1 ≤ i → i ≤ {old} → match newPairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime := by
    intro i hi upper
    rw [lookup i upper]
    exact known i hi upper
  obtain ⟨boundary, runs⟩ := step previous
  by_cases mid : {disj(middle)}
  · exact runs n mid
  · exact tail boundary n (by omega)

end OMA.{reduction_name}
"""


def generate_indexed_snapshot(depth, limit, target, block_depth, deltas=False, fused=False):
    """Check a packed queue snapshot conditional on the corresponding prefix profile."""
    history, queues, last, _ = snapshot_at(depth, limit, target)
    marks, _ = encode_prefix_marks(history)
    cutoff = max(value for _, value in marks)
    yield from generate_history_index(depth, limit, target, 32, fused=fused)
    yield '\n' + Path(__file__).with_name('packed.lean.in').read_text() + '\n'
    last_tree = 'verifiedIndex.lastPositions'
    saved_sound = ('LaneReplayState.sound_of_saved_index history indexedBounds '
                   '(fun _ => factors_primeFactorsList)\n'
                   '    (fun m mem pos => historyFactors_spec pos (large m mem))')
    if fused:
        last_tree = (f'DeadlineTree.overlayPrefix {depth + 1} {cutoff} '
                     'verifiedIndex.lastPositions verifiedIndex.used')
        saved_sound = ('LaneReplayState.sound_of_fused_index history indexedBounds '
                       '(fun _ => factors_primeFactorsList) large')
    saved_last = snapshot_tree(last, depth + 1, block_depth, True)
    yield f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexedLast : PackedDeadlineTree := {saved_last}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedLastEq : indexedLast.expand = {last_tree} := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedLength : indexedPrefix.length = {target} := by decide +kernel

def indexedCheck (lane : ResidueLane) (i due : ℕ) : Bool :=
  checkSavedDeadline {target} (verifiedIndex.contains {depth + 1})
    (indexedLast.lastAt {depth + 1}) Nat.primeFactorsList (lane.value i) due
"""
    def emit_guard(tree, depth, start, lane, name):
        options = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
        if depth <= 10 or tree.left is None:
            code = snapshot_tree(tree, depth, block_depth, True, (target, limit))
            proof = 'by decide +kernel'
        else:
            left, right = name+'L', name+'R'
            yield from emit_guard(tree.left, depth - 1, start, lane, left)
            yield from emit_guard(tree.right, depth - 1, start + (1 << (depth - 1)), lane, right)
            code = f'.split {tree.least} queue_{left} queue_{right}'
            proof = f'PackedDeadlineTree.checkLeaves_split rfl guard_{left} guard_{right}'
        yield options + f'def queue_{name} : PackedDeadlineTree := {code}\n'
        yield options + f'theorem guard_{name} : queue_{name}.checkLeaves (indexedCheck .{lane}) {depth} {start} = true := {proof}\n'
    for tree, field, lane in zip(queues, ('evens', 'oddMultiples', 'coprime'),
                                 ('even', 'oddMultipleOfThree', 'coprimeToSix')):
        yield from emit_guard(bounded_deadlines(tree, target, limit), depth, 0, lane, field)
    yield """
def snapshotQueues : PackedLaneTrees := ⟨queue_evens, queue_oddMultiples, queue_coprime⟩
def indexedSnapshot : PackedLaneState :=
  ⟨indexedPrefix, snapshotQueues, indexedLast⟩
"""
    yield f"""
theorem indexedChecks (lane : ResidueLane) :
    (indexedSnapshot.expand.queues.get lane).checkLeaves (indexedCheck lane) {depth} 0 = true := by
  cases lane
  · exact PackedDeadlineTree.checkLeaves_expand _ _ _ _ ▸ guard_evens
  · exact PackedDeadlineTree.checkLeaves_expand _ _ _ _ ▸ guard_oddMultiples
  · exact PackedDeadlineTree.checkLeaves_expand _ _ _ _ ▸ guard_coprime

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedBounds : ∀ m ∈ indexedPrefix, 0 < m ∧ m ≤ 2 ^ {depth + 1} := by
  have check : indexedPrefix.all (fun m => decide (0 < m ∧ m ≤ 2 ^ {depth + 1})) = true := by
    decide +kernel
  exact fun m hm => of_decide_eq_true (List.all_eq_true.mp check m hm)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedProtected :
    savedQueuesProtected {depth} {limit} indexedPrefix snapshotQueues.expand = true := by
  decide +kernel

theorem indexedSnapshotSound (history : indexedPrefix = OMA.S_oeis_a381616.build {target})
    (large : ∀ m ∈ indexedPrefix, {cutoff} < m → m.Prime) :
    indexedSnapshot.expand.Sound {depth} {limit} {target} :=
  {saved_sound}
    verifiedIndex_eq indexedLastEq
    (by
      intro lane
      change (snapshotQueues.expand.get lane).checkLeaves
        (fun i d => checkSavedDeadline indexedPrefix.length (verifiedIndex.contains {depth + 1})
          (lastAt {depth + 1} indexedLast.expand) Nat.primeFactorsList (lane.value i) d)
        {depth} 0 = true
      rw [indexedLength, ← PackedDeadlineTree.lastAt_expand]
      exact indexedChecks lane)
    indexedProtected

#print axioms indexedSnapshotSound
"""
    yield from generate_prefix_check(depth, limit, target, 1024, indexed=True, deltas=deltas)
    yield f"""
theorem prefixMarkBound (i m : ℕ) (mark : prefixTable.lookup i = some m) : m ≤ {cutoff} := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp mark
  have mem : (i, m) ∈ prefixTable := by rw [eq]; simp
  have bound : prefixTable.all (fun e => decide (e.2 ≤ {cutoff})) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bound _ mem)

theorem packedProfileSnapshotSound (profile : PrefixProfile (fun i => packedTable.lookup i) {target}) :
    indexedSnapshot.expand.Sound {depth} {limit} {target} := by
  have trace : PrefixTrace (fun i => prefixTable.lookup i) {target} indexedPrefix := by
    simpa only [proposedTerms0, List.reverse_reverse] using prefixTrace
  have eq : indexedPrefix = build {target} := by
    symm
    simpa only [proposedTerms0, List.reverse_reverse] using fromPackedProfile profile
  exact indexedSnapshotSound eq (trace.large_prime prefixMarkBound)

#print axioms packedProfileSnapshotSound
"""

def generate_prime_table(bound, chunk):
    """Emit an independently checked prime pool, with one kernel check per interval."""
    basis_bound = isqrt(bound)
    divisors = factor_table(bound)

    def primes_between(start, stop):
        return [n for n in range(max(start, 2), stop) if divisors[n] == n]

    def prime_gaps(start, stop):
        primes = primes_between(start, stop)
        if not primes:
            return '[]'
        gaps = [p - previous for p, previous in zip(primes, [start, *primes[:-1]])]
        bits = max(1, max(gaps).bit_length())
        packed = sum(gap << (bits * i) for i, gap in enumerate(gaps))
        return f'unpackPrimeGaps {1 << bits} {len(gaps)} {start} {packed:#x}'

    yield f"""
open A381616Certificate
def smallPrimes : List ℕ := {primes_between(2, basis_bound + 1)}
theorem smallPrimesEq : smallPrimes = initialPrimes {basis_bound} := by decide +kernel
theorem smallPrimesComplete (p : ℕ) : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ {basis_bound} := by
  rw [smallPrimesEq]
  simpa using (initialPrimes_spec {basis_bound}).2 p
"""
    blocks = []
    for i, start in enumerate(range(0, bound + 1, chunk)):
        size = min(chunk, bound + 1 - start)
        blocks.append((i, start, size))
        yield f"""
def primeValues{i} : List ℕ := {prime_gaps(start, start + size)}
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck{i} : primeSegment smallPrimes {start} {size} = primeValues{i} := by
  decide +kernel
"""
    prior = '[]'
    proof = 'trivial'
    for i, start, size in reversed(blocks):
        yield f"""
def primeBlocks{i} : List (ℕ × List ℕ) := ({size}, primeValues{i}) :: {prior}
theorem primeCertificate{i} : PrimeChunks smallPrimes {start} primeBlocks{i} :=
  ⟨primeCheck{i}, {proof}⟩
"""
        prior = f'primeBlocks{i}'
        proof = f'primeCertificate{i}'
    yield f"""
def verifiedPrimes : List ℕ := primeBlocks0.flatMap Prod.snd
set_option maxRecDepth 10000 in
theorem verifiedPrimePool : PrimePool {bound} [] verifiedPrimes :=
  PrimeChunks.pool smallPrimesComplete (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide)))
    (by decide +kernel) primeCertificate0
"""


def generate_prefix_check(depth, limit, target, chunk, indexed=False, deltas=False,
                          reuse_pool=False, remaining_drop=None):
    history, _, _, _ = snapshot_at(depth, limit, target)
    marks, packed = encode_prefix_marks(history, deltas)
    if not reuse_pool:
        yield from generate_prime_table(max(history), chunk)
    yield '\nopen OMA.S_oeis_a381616\n'
    if indexed:
        yield 'def proposedTerms0 := indexedPrefix.reverse\n'
    else:
        prior = '[]'
        for i, start in reversed(list(enumerate(range(0, target, 128)))):
            values = ' :: '.join(map(str, history[start:start + 128]))
            yield f'def proposedTerms{i} : List ℕ := {values} :: {prior}\n'
            prior = f'proposedTerms{i}'
    rows = ', '.join(f'({i}, {m})' for i, m in marks)
    yield f"""
def prefixTable : List (ℕ × ℕ) := [{rows}]
def packedTable : List (ℕ × ℕ) :=
{packed}set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem marksEq : packedTable = prefixTable := by decide +kernel

"""
    if remaining_drop is None:
        yield """
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  decide +kernel

"""
    else:
        yield f"""
def prefixRemainingPrimes := verifiedPrimes.drop {remaining_drop}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefixExact :
    verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes = some ([], prefixRemainingPrimes) := by
  decide +kernel

theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  rw [checkedPrefixExact]
  rfl

"""
    yield f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixTrace : PrefixTrace (fun i => prefixTable.lookup i) {target} proposedTerms0.reverse := by
  have ht := verifyPrefix_trace verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefix
  rw [show proposedTerms0.length = {target} by decide +kernel] at ht
  exact ht

theorem fromPackedProfile (known : PrefixProfile (fun i => packedTable.lookup i) {target}) :
    build {target} = proposedTerms0.reverse := by
  rw [marksEq] at known
  exact prefixTrace.build_eq known
"""


def generate_history_index(depth, limit, target, chunk, fused=False, short_cap=None):
    """Build the last-position and membership indexes in bounded kernel reductions."""
    history, _, _, _ = snapshot_at(depth, limit, target)
    marks, _ = encode_prefix_marks(history)
    cutoff = max(value for _, value in marks)
    index_depth = depth + 1
    computation = f'indexHistory {index_depth} (historyFactors {cutoff})'
    checkpoint = f'ComputedHistoryIndex {index_depth} (historyFactors {cutoff})'
    if fused:
        yield '\n' + Path(__file__).with_name('fused_index.lean.in').read_text() + '\n'
        computation = f'fusedHistory {index_depth} {cutoff}'
        checkpoint = f'ComputedFusedHistoryIndex {index_depth} {cutoff}'
    if short_cap is not None:
        yield '\n' + Path(__file__).with_name('short_index.lean.in').read_text() + '\n'
        short_depth = max(1, (short_cap - 1).bit_length())
        computation = f'shortHistoryIndex {short_depth} {short_cap}'
        checkpoint = f'ComputedShortHistoryIndex {short_depth} {short_cap}'
    prior, previous_history, previous_eq = 'emptyIndex', '[]', 'rfl'
    yield f"""
open A381616Certificate
def emptyIndex := {computation} []
"""
    for i, start in enumerate(range(0, target, chunk), 1):
        block = ', '.join(map(str, reversed(history[start:start + chunk])))
        yield f"""
def indexTerms{i} : List ℕ := [{block}]
def indexHistory{i} := indexTerms{i} ++ {previous_history}
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint{i} : {checkpoint} indexTerms{i} {prior} := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState{i} : HistoryIndex := indexCheckpoint{i}.val
theorem indexEq{i} : {computation} indexHistory{i} = indexState{i} :=
  indexCheckpoint{i}.index_eq {previous_eq}
"""
        prior = f'indexState{i}'
        previous_history = f'indexHistory{i}'
        previous_eq = f'indexEq{i}'
    yield f"""
def indexedPrefix : List ℕ := {previous_history}
def verifiedIndex : HistoryIndex := {prior}
theorem verifiedIndex_eq : {computation} indexedPrefix = verifiedIndex :=
  {previous_eq}
"""


def reduce_checkpoint(depth, limit, chunk, prior, subchunk):
    if subchunk is None or chunk <= subchunk:
        return '  conv_lhs => cbv\n'
    blocks = [min(subchunk, chunk - offset) for offset in range(0, chunk, subchunk)]
    total = ' + '.join(map(str, blocks))
    rewrites = ', '.join(['advance_add'] * (len(blocks) - 1))
    steps = [
        '  conv_lhs =>',
        f'    change advance {depth} {limit} Nat.primeFactorsList ({total}) {prior}',
        f'    rw [{rewrites}]',
    ]
    for depth_in_term in range(len(blocks) - 1, 0, -1):
        steps.append('    conv =>')
        steps.extend(['      arg 5'] * depth_in_term)
        steps.append('      cbv')
    return '\n'.join([*steps, '    cbv', ''])


def generate_computed(depth, limit, chunk, count, subchunk=None, lanes=False):
    """Emit checkpoint commands that normalize their states in Lean."""
    state = 'LaneReplayState' if lanes else 'ReplayState'
    checkpoint_type = 'ComputedLaneCheckpoint' if lanes else 'ComputedCheckpoint'
    initial_sound = 'LaneReplayState.initial_sound' if lanes else 'initial_sound'
    yield f"""
open A381616Certificate
def initialCheckpoint : ℕ × {state} := (0, {state}.initial)
theorem sound0 : initialCheckpoint.2.Sound {depth} {limit} initialCheckpoint.1 :=
  {initial_sound} _ _
"""
    prior = 'initialCheckpoint'
    for i in range(1, count + 1):
        yield f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def checkpoint{i} : {checkpoint_type} {depth} {limit} {chunk} {prior} := by
  refine ⟨?_, ?_⟩
  swap
{reduce_checkpoint(depth, limit, chunk, prior, subchunk)}theorem sound{i} : checkpoint{i}.Valid := checkpoint{i}.sound sound{i - 1}
def checkpointState{i} : ℕ × {state} := checkpoint{i}.val
"""
        prior = f'checkpointState{i}'


def witness_rows():
    table = Path(__file__).with_name('witnesses.txt').read_text()
    return [tuple(map(int, row.split())) for row in table.splitlines()]


def witness_checkpoints(depth, limit, chunk, count, lanes=False):
    pending = {length: start + length for length, start, _ in witness_rows()}
    sources = {}
    history = []
    simulate = lane_checkpoint_terms if lanes else replay_checkpoints
    for checkpoint, tick, terms, *_ in simulate(depth, limit, chunk, count):
        history.extend(terms)
        for length, end in list(pending.items()):
            if end <= tick + len(terms):
                state = f'checkpoint{checkpoint}.val'
                window = list(reversed(history[max(0, end - length - 2):end]))
                sources[length] = (f'{state}.2.history', f'{state}.1', f'sound{checkpoint}.1', window)
                del pending[length]
    if pending:
        raise ValueError(f'not enough checkpoints for witness lengths {sorted(pending)}')
    return sources


def generate_witnesses(sources, conditional=False):
    rows = witness_rows()
    yield '\nopen OMA.S_oeis_a381616\n'
    for length, start, _ in rows:
        history, tick, correct, window = sources[length]
        window = ", ".join(map(str, window))
        premise = f' ({correct} : {history} = build {tick})' if conditional else ''
        yield f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run{length}{premise} : IsRunStart {length} {start} := by
  apply sliceRun_sound (window := [{window}]) {correct} (by decide) (by decide) (by decide) (by rfl)
  decide +kernel
"""
    if not conditional:
        yield """
theorem OMA.solution : OMA.R_oeis_a381616_R1.H1 := by
  intro n hn hmax
  interval_cases n
"""
        for length, start, _ in rows:
            yield f'  · exact ⟨{start}, by decide, run{length}⟩\n'


def put_varint(stream, number):
    while number >= 128:
        stream.append((number & 127) | 128)
        number >>= 7
    stream.append(number)


def patch_streams(depth, limit, chunk, count):
    names = ('history', 'deadline_keys', 'deadline_values', 'last_keys', 'last_values')
    streams = {name: bytearray() for name in names}
    for _, tick, terms, _, _, deadlines, last in replay_checkpoints(depth, limit, chunk, count):
        put_varint(streams['history'], len(terms))
        for term in terms:
            put_varint(streams['history'], term)
        for label, patch in (('deadline', deadlines), ('last', last)):
            keys, values = streams[f'{label}_keys'], streams[f'{label}_values']
            put_varint(keys, len(patch))
            previous = -1
            for key, value in sorted(patch.items()):
                put_varint(keys, key - previous - 1)
                previous = key
                if label == 'deadline':
                    # Zero marks a used candidate. Other values encode its blocking position.
                    value = 0 if value == limit else value - key
                else:
                    value -= tick
                put_varint(values, value)
    return streams


def lz_pack(data):
    """Emit literal runs or backward copies of 4 to 131 bytes."""
    out = bytearray()
    last = {}
    literals = bytearray()
    i = 0

    def flush():
        if literals:
            out.append(len(literals))
            out.extend(literals)
            literals.clear()

    while i < len(data):
        key = bytes(data[i:i + 4])
        old = last.get(key, -65536)
        distance = i - old
        size = 0
        if len(key) == 4 and distance <= 65535:
            size = 4
            while size < 131 and i + size < len(data) and data[i + size] == data[old + size]:
                size += 1
        if size:
            flush()
            out.extend((128 + size - 4, distance % 256, distance // 256))
        else:
            size = 1
            literals.append(data[i])
            if len(literals) == 127:
                flush()
        for j in range(i, i + size):
            last[bytes(data[j:j + 4])] = j
        i += size
    flush()
    return out

def pack_patches(depth, limit, chunk, count):
    streams = patch_streams(depth, limit, chunk, count)
    return {name: base64.b64encode(lz_pack(stream)).decode('ascii')
            for name, stream in streams.items()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--depth', type=int, default=17)
    parser.add_argument('--limit', type=int, default=12110)
    parser.add_argument('--chunk', type=int, default=100)
    parser.add_argument('--lanes', action='store_true', help='use residue queues in computed checkpoints')
    parser.add_argument('--subchunk', type=int, help='bound each reduction within a computed checkpoint')
    parser.add_argument('--count', type=int, default=2)
    parser.add_argument('--witnesses', action='store_true', help='append the H1 witness proof after computed checkpoints')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--computed', action='store_true', help='normalize checkpoints inside Lean')
    mode.add_argument('--index-prefix', type=int, help='build the indexes for the prescribed history')
    mode.add_argument('--verify-prefix', type=int, help='certify a history conditional on its compact profile')
    mode.add_argument('--next-prefix-reduction', type=int, nargs=2, metavar=('OLD', 'NEW'),
                      help='split a continuation between two compact prefix boundaries')
    parser.add_argument('--short-index', type=int, metavar='CAP', help='index factors and use only values at or below CAP')
    parser.add_argument('--fused-index', action='store_true', help='reuse positions for large primes in history indexes')
    parser.add_argument('--delta-marks', action='store_true', help='encode the generated profile using position gaps')
    parser.add_argument('--parent-delta-marks', action='store_true', help='the parent prefix uses position gaps')
    parser.add_argument('--parent', help='reduction ID whose H2 is being split')
    mode.add_argument('--prefix-reduction', type=int, help='emit the conditional H1 split at this term')
    mode.add_argument('--prime-table', type=int, help='certify all primes up to this bound')
    mode.add_argument('--indexed-snapshot', type=int, help='certify packed queues from the compact prefix profile')
    mode.add_argument('--snapshot', type=int, help='emit the residue-queue state at this term')
    parser.add_argument('--packed-runtime', action='store_true', help='keep saved blocks encoded during replay')
    parser.add_argument('--block-depth', type=int, default=8, help='maximum packed snapshot subtree depth')
    mode.add_argument('--packed', action='store_true', help='emit compressed patch data as JSON')
    args = parser.parse_args()
    if args.lanes and (not args.computed or args.subchunk is not None):
        parser.error('--lanes requires --computed and does not support --subchunk')
    if args.subchunk is not None and (not args.computed or args.subchunk <= 0):
        parser.error('--subchunk requires --computed and a positive size')
    if args.next_prefix_reduction is not None:
        old, new = args.next_prefix_reduction
        parent_pattern = r'oeis-a381616\.R1\.H1\.R1(?:\.H2\.R1)*'
        if not (0 < old < new <= args.limit and re.fullmatch(parent_pattern, args.parent or '')):
            parser.error('--next-prefix-reduction requires increasing boundaries and --parent')
        args.output.write_text(''.join(generate_next_prefix_reduction(
            args.depth, args.limit, old, new, args.parent, args.delta_marks, args.parent_delta_marks)))
        raise SystemExit(0)
    if args.prefix_reduction is not None:
        if not 0 < args.prefix_reduction < args.limit or args.witnesses:
            parser.error('--prefix-reduction requires a split inside the replay and no --witnesses')
        args.output.write_text(''.join(generate_prefix_reduction(args.depth, args.limit, args.prefix_reduction)))
        raise SystemExit(0)
    if args.short_index is not None and (args.index_prefix is None or
            args.short_index < 2 or args.fused_index):
        parser.error('--short-index requires --index-prefix and a cap of at least two; omit --fused-index')
    if args.index_prefix is not None and (not 0 < args.index_prefix <= args.limit or args.chunk <= 0):
        parser.error('--index-prefix requires a positive index within the replay limit and positive chunk size')
    if args.verify_prefix is not None and (not 0 < args.verify_prefix <= args.limit or args.chunk <= 0):
        parser.error('--verify-prefix requires a positive index within the replay limit and positive chunk size')
    if args.prime_table is not None and (args.prime_table < 0 or args.chunk <= 0):
        parser.error('--prime-table requires a nonnegative bound and positive chunk size')
    if args.packed_runtime and args.snapshot is None:
        parser.error('--packed-runtime requires --snapshot')
    if args.indexed_snapshot is not None and (not 0 < args.indexed_snapshot <= args.limit or args.block_depth < 0):
        parser.error('--indexed-snapshot requires a positive index within the limit and a nonnegative block depth')
    if args.snapshot is not None and (not 0 <= args.snapshot <= args.limit or args.block_depth < 0):
        parser.error('--snapshot requires an index within the replay limit and a nonnegative block depth')
    if args.witnesses and not args.computed:
        parser.error('--witnesses requires --computed')
    if args.packed:
        packed = pack_patches(args.depth, args.limit, args.chunk, args.count)
        args.output.write_text(json.dumps(packed) + '\n')
        raise SystemExit(0)
    base = Path(__file__).with_name('scheduler.lean.in').read_text()
    if args.packed_runtime:
        base += '\n' + Path(__file__).with_name('packed.lean.in').read_text()
    if args.witnesses:
        base = base.replace('import OMAStatements.S_oeis_a381616', 'import OMAReductions.R_oeis_a381616_R1', 1)
    with args.output.open('w') as stream:
        stream.write(base)
        if args.index_prefix is not None:
            stream.writelines(generate_history_index(args.depth, args.limit, args.index_prefix, args.chunk, args.fused_index, args.short_index))
        elif args.verify_prefix is not None:
            stream.writelines(generate_prefix_check(args.depth, args.limit, args.verify_prefix, args.chunk, deltas=args.delta_marks))
        elif args.prime_table is not None:
            stream.writelines(generate_prime_table(args.prime_table, args.chunk))
        elif args.indexed_snapshot is not None:
            stream.writelines(generate_indexed_snapshot(args.depth, args.limit, args.indexed_snapshot, args.block_depth, args.delta_marks, args.fused_index))
        elif args.snapshot is not None:
            stream.writelines(generate_snapshot(args.depth, args.limit, args.snapshot, args.block_depth, args.packed_runtime))
        elif args.computed:
            stream.writelines(generate_computed(args.depth, args.limit, args.chunk, args.count, args.subchunk, args.lanes))
        else:
            stream.writelines(generate(args.depth, args.limit, args.chunk, args.count))
        if args.witnesses:
            sources = witness_checkpoints(args.depth, args.limit, args.chunk, args.count, args.lanes)
            stream.writelines(generate_witnesses(sources))
