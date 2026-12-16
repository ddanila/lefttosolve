"""Check both OEIS tables against the greedy rule and residue invariant."""
import sys


def prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17):
        if n % p == 0:
            return n == p
    # Deterministic trial division for the remaining small inputs.
    d = 19
    while d*d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def check(path, start):
    rows = 0
    s = start
    with open(path) as table:
        for line in table:
            if not line.strip() or line.startswith('#'):
                continue
            i, length = map(int, line.split())
            rows += 1
            if i != rows or length < 1:
                raise ValueError(line)
            for k in range(1, length + 1):
                total = 6*s*(s+k-1) + (k-1)*(2*k-1)
                if (total % 6 == 0 and prime(total//6)) != (k == length):
                    raise ValueError((path, i, s, k))
            if (2*s + length) % 4 != 3:
                raise ValueError((path, i, s, length))
            s += length
    print(path, rows, s)


if __name__ == '__main__':
    check(sys.argv[1], 0)
    check(sys.argv[2], 1)
