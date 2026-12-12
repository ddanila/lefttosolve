"""Screen fixed near-origin templates for six-step closure under Rule 137."""

import argparse
from functools import cache
from itertools import chain, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

NEIGHBORHOOD = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))
TARGET = {(x, 0) for x in range(9)} | {(2, 1)}
RETURN = 6


def orbit(x, y):
    """Choose one coordinate from each reflection-and-swap orbit."""
    return max(abs(x), abs(y)), min(abs(x), abs(y))


def transition(time, values):
    code = 580 if time % 2 else 886
    center, *neighbors = values
    return (code >> (center + 2 * sum(neighbors))) & 1


@cache
def seed_orbit(time, x, y):
    if time == 0:
        return int((x, y) == (0, 0))
    return transition(time - 1, [
        seed_orbit(time - 1, *orbit(x + dx, y + dy))
        for dx, dy in NEIGHBORHOOD
    ])


def screen(radius, start, solver, cnf):
    variables = {}
    gates = []

    def variable(time, x, y):
        key = (time, *orbit(x, y))
        return variables.setdefault(key, len(variables) + 1)

    for step in range(1, RETURN + 1):
        for x in range(radius + RETURN - step + 1):
            for y in range(x + 1):
                output = variable(step, x, y)
                inputs = [variable(step - 1, x + dx, y + dy) for dx, dy in NEIGHBORHOOD]
                for values in product((0, 1), repeat=5):
                    antecedent = [-i if bit else i for i, bit in zip(inputs, values)]
                    bit = transition(start + step - 1, values)
                    gates.append(antecedent + [output if bit else -output])

    keep = {(x, y): seed_orbit(start, x, y)
            for x in range(radius + 1) for y in range(x + 1)}
    iteration = 0
    while TARGET & keep.keys():
        pins = [[variable(0, *xy) if bit else -variable(0, *xy)]
                for xy, bit in keep.items()]
        disagreement = [-variable(RETURN, *xy) if bit else variable(RETURN, *xy)
                        for xy, bit in keep.items()]
        with cnf.open('w') as stream:
            print('p cnf', len(variables), len(gates) + len(pins) + 1, file=stream)
            for clause in chain(gates, pins, [disagreement]):
                print(*clause, 0, file=stream)
        run = subprocess.run([solver, '-q', cnf], capture_output=True, text=True, timeout=30)
        if run.returncode == 20:
            return f'solver reported closure after {iteration} witnesses, {len(keep)} cells retained'
        if run.returncode != 10:
            raise RuntimeError(run.stdout + run.stderr)
        model = {int(lit) for line in run.stdout.splitlines() if line.startswith('v ')
                 for lit in line.split()[1:]}

        @cache
        def replay(step, x, y):
            if step == 0:
                index = variables[(0, x, y)]
                if index not in model and -index not in model:
                    raise ValueError(f'missing input {index}')
                return int(index in model)
            return transition(start + step - 1, [
                replay(step - 1, *orbit(x + dx, y + dy))
                for dx, dy in NEIGHBORHOOD
            ])

        if any(replay(0, *xy) != bit for xy, bit in keep.items()):
            raise ValueError('solver model violates the retained template')
        mismatches = [xy for xy, bit in keep.items() if replay(RETURN, *xy) != bit]
        if not mismatches:
            raise ValueError('replay did not reproduce a mismatch')
        # A witness satisfying the current template also satisfies every
        # subset of it. No closed subset can retain a cell it changes.
        for cell in mismatches:
            del keep[cell]
        iteration += 1
    return f'all target cells eliminated by {iteration} replayed witnesses'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cadical', default='cadical')
    parser.add_argument('--radii', type=int, nargs='+', default=[8, 12, 16, 24])
    args = parser.parse_args()
    if any(radius < 8 for radius in args.radii):
        parser.error('each radius must include all target cells')
    with TemporaryDirectory() as work:
        cnf = Path(work) / 'closure.cnf'
        for radius in args.radii:
            for start in (12, 18):
                result = screen(radius, start, args.cadical, cnf)
                print(f'radius {radius}, generation {start}: {result}', flush=True)


if __name__ == '__main__':
    main()
