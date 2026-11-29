import argparse
from collections import Counter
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


def mating_sites(ants):
    males = {ant[:2] for ant in ants if ant[3]}
    females = {ant[:2] for ant in ants if not ant[3]}
    return males & females


def protected_core(ants, black, period=8):
    """Keep periodic ant paths supported by occupancy in every phase."""
    occupied = {ant[:2] for ant in ants}
    paths = []
    for ant in ants:
        path = [ant]
        for time in range(period):
            path.append(move(path[-1], black, time))
            if path[-1][:2] not in occupied:
                break
        if len(path) == period + 1 and path[-1] == ant:
            paths.append(path[:-1])

    while paths:
        phases = [{path[time] for path in paths} for time in range(period)]
        cover = [{ant[:2] for ant in phase} for phase in phases]
        always_occupied = set.intersection(*cover)
        retained = [path for path in paths if all(ant[:2] in always_occupied for ant in path)]
        if len(retained) == len(paths):
            if not all(mating_sites(phase) for phase in phases):
                return None
            for time, phase in enumerate(phases):
                assert cover[time] == always_occupied
                assert {move(ant, black, time) for ant in phase} == phases[(time + 1) % period]
            return phases
        paths = retained
    return None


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
        if time == 224:
            phases = protected_core(ants, black)
            assert phases is not None
            print("protected ants at iteration 224:", sorted(phases[0]))
            print("mating sites by phase:", [sorted(mating_sites(p)) for p in phases])
    assert mating_times[:len(data[326169])] == data[326169]
    assert mating_times[27] == 156
    print("all published mating times and all three sibling counts through 399 agree")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description="Verify the mating sequence and its eight-step invariant.")
    parser.add_argument('data_dir', type=Path, help='directory containing the four OEIS b-files')
    check(parser.parse_args().data_dir)
