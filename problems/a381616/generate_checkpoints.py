"""Generate concrete A381616 replay checkpoints and kernel equality obligations."""
import argparse
from dataclasses import dataclass
from math import isqrt
from pathlib import Path


@dataclass(frozen=True)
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

    def lean(self):
        if self.left is None:
            return f'(.uniform {self.least})'
        return f'(.split {self.least} {self.left.lean()} {self.right.lean()})'


def factor_table(width):
    divisor = list(range(width + 1))
    for p in range(2, isqrt(width) + 1):
        if divisor[p] == p:
            for m in range(p * p, width + 1, p):
                if divisor[m] == m:
                    divisor[m] = p
    return divisor


def generate(depth, limit, chunk, count):
    width = 1 << depth
    divisors = factor_table(width)
    position = [0] * (width + 1)
    deadlines = last = Tree()
    history = []
    yield f'''open A381616Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def state0 := ReplayState.initial
theorem sound0 : state0.Sound {depth} {limit} 0 := initial_sound _ _
'''
    for checkpoint in range(1, count + 1):
        old_index = len(history)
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
                deadlines = deadlines.write(width, index, position[blocker] + value)
                continue
            history.append(value)
            deadlines = deadlines.write(width, index, limit)
            for p in factors:
                position[p] = len(history)
                last = last.write(width, p - 1, len(history))
        new_index = len(history)
        reverse = ', '.join(map(str, reversed(history)))
        yield f'''
def state{checkpoint} : ReplayState :=
  ⟨[{reverse}], {deadlines.lean()}, {last.lean()}⟩
theorem transition{checkpoint} :
    state{checkpoint - 1}.run {depth} {limit} Nat.primeFactorsList {chunk} {old_index}
      = ({new_index}, state{checkpoint}) := by decide +kernel
theorem sound{checkpoint} : state{checkpoint}.Sound {depth} {limit} {new_index} :=
  ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm)
    sound{checkpoint - 1} transition{checkpoint}
'''
        if new_index == limit:
            break


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--depth', type=int, default=17)
    parser.add_argument('--limit', type=int, default=12110)
    parser.add_argument('--chunk', type=int, default=100)
    parser.add_argument('--count', type=int, default=2)
    args = parser.parse_args()
    base = Path(__file__).with_name('scheduler.lean.in').read_text()
    with args.output.open('w') as stream:
        stream.write(base)
        stream.writelines(generate(args.depth, args.limit, args.chunk, args.count))
