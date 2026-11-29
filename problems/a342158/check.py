import argparse
from pathlib import Path


def sequence(size):
    used = {1}
    current = 1
    pending = None
    least_unused = 2
    yield current
    for _ in range(1, size):
        candidate = least_unused
        while True:
            if candidate not in used:
                digits = str(candidate)
                first = int(digits[0])
                remainder = current % first
                accepts = remainder > 0 if len(digits) == 1 else remainder == int(digits[1])
                if (pending is None or pending == first) and accepts:
                    break
            candidate += 1
        pending = remainder if candidate < 10 else None
        current = candidate
        used.add(current)
        while least_unused in used:
            least_unused += 1
        yield current


def check(path):
    expected = [int(line.split()[1]) for line in path.read_text().splitlines()
                if line.strip() and not line.startswith('#')]
    actual = list(sequence(len(expected)))
    assert actual == expected
    assert set(range(1, 10)) <= set(actual)
    assert len(set(actual)) == len(actual)
    assert all(len(digits) == 1 or digits[1] < digits[0] for digits in map(str, actual))
    print(f'all {len(expected)} published terms match, and every digit 1–9 occurs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Check the A342158 greedy sequence.')
    parser.add_argument('bfile', type=Path)
    check(parser.parse_args().bfile)
