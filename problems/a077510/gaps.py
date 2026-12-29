"""Cross-check the small inputs in Lu and Deng, Theorem 1, using trial division."""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def gaps():
    p = 2
    count = 1
    while p <= 60_184:
        q = p + 1
        while not prime(q):
            q += 1
        if q - p > count:
            raise ValueError(f"gap bound fails at {p}")
        yield p, q, count
        p = q
        count += 1


def main():
    rows = list(gaps())
    if not (rows[-1][0] <= 60_184 < rows[-1][1]):
        raise ValueError("incomplete range")
    tight = [p for p, q, count in rows if q - p == count]
    if tight != [2, 3, 7]:
        raise ValueError(f"unexpected equality cases {tight}")
    first = next(row for row in rows if row[0] <= 451 < row[1])
    print(f"Checked {len(rows)} consecutive prime gaps, last triple {rows[-1]}")
    print(f"Equality at {tight}, first target k = 451 lies in {first}")


if __name__ == "__main__":
    main()
