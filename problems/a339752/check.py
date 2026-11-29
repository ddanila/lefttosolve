import argparse
from pathlib import Path

def count(d, n):
    total = 0
    place = 1
    while place <= n:
        high, remainder = divmod(n, 10 * place)
        digit, low = divmod(remainder, place)
        if d or high:
            total += (high - (d == 0)) * place
            total += place if digit > d else low + 1 if digit == d else 0
        place *= 10
    return total

def hits(d, upper):
    stack = [(1, upper, 0, count(d, upper))]
    found = []
    visits = 0
    while stack:
        lo, hi, before, after = stack.pop()
        visits += 1
        if before >= hi or after < lo:
            continue
        if lo == hi:
            found.append(lo)
            continue
        mid = (lo + hi) // 2
        split = count(d, mid)
        stack.append((mid + 1, hi, split, after))
        stack.append((lo, mid, before, split))
    return found, visits

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Check A339752 through the finite cutoff.')
    parser.add_argument('bfile', type=Path)
    args = parser.parse_args()
    found = set()
    for d in range(10):
        result, visits = hits(d, 2*10**13)
        print(d, len(result), max(result, default=0), visits, flush=True)
        found.update(result)
    expected = {int(line.split()[1]) for line in args.bfile.read_text().splitlines()
                if line and not line.startswith('#')}
    print('published', len(expected), 'computed', len(found), 'extra', sorted(found-expected), 'missing', sorted(expected-found))
    assert found == expected
