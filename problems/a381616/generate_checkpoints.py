"""Generate concrete A381616 replay checkpoints and kernel equality obligations."""
import argparse
import base64
import json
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


def lane_checkpoint_terms(depth, limit, chunk, count):
    """Simulate the residue queues and report the terms added per checkpoint."""
    width = 1 << depth
    divisors = factor_table(2 * width)
    last = [0] * (2 * width + 1)
    queues = [Tree(), Tree(), Tree()]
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
                break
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
        yield checkpoint, start, terms
        if tick == limit:
            break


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
"""
        prior = f'checkpoint{i}.val'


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
    mode.add_argument('--packed', action='store_true', help='emit compressed patch data as JSON')
    args = parser.parse_args()
    if args.lanes and (not args.computed or args.subchunk is not None):
        parser.error('--lanes requires --computed and does not support --subchunk')
    if args.subchunk is not None and (not args.computed or args.subchunk <= 0):
        parser.error('--subchunk requires --computed and a positive size')
    if args.witnesses and not args.computed:
        parser.error('--witnesses requires --computed')
    if args.packed:
        packed = pack_patches(args.depth, args.limit, args.chunk, args.count)
        args.output.write_text(json.dumps(packed) + '\n')
        raise SystemExit(0)
    base = Path(__file__).with_name('scheduler.lean.in').read_text()
    if args.witnesses:
        base = base.replace('import OMAStatements.S_oeis_a381616', 'import OMAReductions.R_oeis_a381616_R1', 1)
    with args.output.open('w') as stream:
        stream.write(base)
        if args.computed:
            stream.writelines(generate_computed(args.depth, args.limit, args.chunk, args.count, args.subchunk, args.lanes))
        else:
            stream.writelines(generate(args.depth, args.limit, args.chunk, args.count))
        if args.witnesses:
            sources = witness_checkpoints(args.depth, args.limit, args.chunk, args.count, args.lanes)
            stream.writelines(generate_witnesses(sources))
