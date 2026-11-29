import argparse
from collections import Counter, defaultdict
from pathlib import Path

DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))

def states(limit):
    ants = Counter({(0, 0, 0, True): 1, (2, 0, 2, False): 1})
    black = set()
    eggs = Counter()
    yield ants, black, eggs, set()
    for _ in range(limit):
        occupied = {(x, y) for x, y, _, _ in ants}
        moved = Counter()
        counts = Counter()
        for (x, y, direction, male), number in ants.items():
            heading = (direction + (-1 if (x, y) in black else 1)) % 4
            dx, dy = DIRECTIONS[heading]
            moved[x + dx, y + dy, heading, male] += number
            counts[x + dx, y + dy, male] += number
        black = black ^ occupied
        for (x, y), number in list(eggs.items()):
            if counts[x, y, True] == counts[x, y, False] == 0:
                moved[x, y, 0, (x, y) not in black] += 1
                if number == 1:
                    del eggs[x, y]
                else:
                    eggs[x, y] = number - 1
        mating = set()
        for (x, y, male), males in counts.items():
            if male and counts[x, y, False] > 0:
                eggs[x, y] += min(males, counts[x, y, False])
                mating.add((x, y))
        ants = moved
        yield ants, black, eggs, mating



def move(ant, black, time):
    x, y, d, male = ant
    d = (d + (-1 if ((x, y) in black) ^ bool(time % 2) else 1)) % 4
    dx, dy = DIRECTIONS[d]
    return x + dx, y + dy, d, male


def loops(ants, black):
    on_cell = defaultdict(list)
    for ant in ants:
        on_cell[ant[:2]].append(ant)
    for x, y in on_cell:
        square = {(x + dx, y + dy) for dx in range(2) for dy in range(2)}
        if not square <= on_cell.keys():
            continue
        loop = [set() for _ in range(4)]
        for point in square:
            for ant in on_cell[point]:
                path = [ant]
                for time in range(4):
                    path.append(move(path[-1], black, time))
                    if path[-1][:2] not in square:
                        break
                if len(path) == 5 and path[-1] == ant:
                    for time in range(4):
                        loop[time].add(path[time])
        if all({ant[:2] for ant in phase} == square for phase in loop):
            yield loop


def mating_sites(ants):
    males = {ant[:2] for ant in ants if ant[3]}
    females = {ant[:2] for ant in ants if not ant[3]}
    return males & females


def combine(cores):
    return [set().union(*(core[phase] for core in cores)) for phase in range(4)]


def protected_core(ants, black):
    cores = list(loops(ants, black))
    if not all(mating_sites(phase) for phase in combine(cores)):
        return None
    for i in reversed(range(len(cores))):
        smaller = cores[:i] + cores[i + 1:]
        if all(mating_sites(phase) for phase in combine(smaller)):
            cores = smaller
    phases = combine(cores)
    cells = {ant[:2] for ant in phases[0]}
    for i, phase in enumerate(phases):
        assert {ant[:2] for ant in phase} == cells
        assert {move(ant, black, i) for ant in phase} == phases[(i + 1) % 4]
        assert mating_sites(phase)
    return phases


def check(data_dir):
    data = {
        n: [int(line.split()[1]) for line in (data_dir / f'b{n}.txt').read_text().splitlines()
            if line.strip() and not line.startswith('#')]
        for n in range(326166, 326170)
    }
    mating_times = []
    for time, (ants, black, eggs, mating) in enumerate(states(399)):
        if mating:
            mating_times.append(time)
        for n, value in ((326166, ants.total()), (326167, len(black)), (326168, eggs.total())):
            assert value == data[n][time], (n, time, value, data[n][time])
        if time >= 156:
            assert mating, time
        if time == 249:
            phases = protected_core(ants, black)
            assert phases is not None
            print("protected ants at iteration 249:", sorted(phases[0]))
            print("mating sites by phase:", [sorted(mating_sites(p)) for p in phases])
    assert mating_times[:len(data[326169])] == data[326169]
    assert mating_times[27] == 156
    print("all published mating times and all three sibling counts through 399 agree")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description="Verify the mating sequence and its four-step invariant.")
    parser.add_argument('data_dir', type=Path, help='directory containing the four OEIS b-files')
    check(parser.parse_args().data_dir)
