"""Cross-check the decimal encoding and the 81-residue argument."""
import itertools
import sys
from pathlib import Path


def check_run(a, d, length, t, r):
    n = (a * 10**length + d * ((10**length - 1) // 9)) * 10**t + r
    assert 9*n + d*10**t == (9*a + d)*10**(t + length) + 9*r
    if length > 3*t + 10:
        power = 4 if d in (3, 6) else 2
        assert '0' in str(n**power)
    return n


def main():
    for residue in range(81):
        if residue % 3:
            assert '0' in str(residue * 10**9 // 81).zfill(9)
    count = 0
    for t in range(32):
        for suffix in sorted({0, 10**t // 2, 10**t - 1}):
            for prefix, digit, extra in itertools.product((0, 1, 237), range(1, 10), (0, 1, 17)):
                check_run(prefix, digit, 3*t + 11 + extra, t, suffix)
                count += 1
    print(f'Checked all 54 units and {count} constructed runs.')
    if len(sys.argv) > 1:
        rows = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()
                if line.strip() and not line.startswith('#')]
        assert len(rows) >= 191
        for i, (index, digits) in enumerate(rows[:191], 1):
            assert int(index) == i
            n = int(digits)
            assert all('0' not in str(n**k) for k in range(7))
            end = 0
            for d, group in itertools.groupby(digits):
                length = len(list(group))
                a = int(digits[:end] or '0')
                end += length
                t = len(digits) - end
                r = int(digits[end:] or '0')
                assert check_run(a, int(d), length, t, r) == n
                assert length <= 3*t + 10
        print('Checked all runs in the first 191 terms of A253647.')


if __name__ == '__main__':
    main()
