"""Finite experiment for mo-315770.R3.H2, using the largest prime divisor."""

from math import lcm


def scan(limit):
    largest = [0] * (limit + 1)
    divisors = [[] for _ in range(limit // 2 + 1)]
    for s in range(1, limit + 1):
        if s > 1 and not largest[s]:
            for n in range(s, limit + 1, s):
                largest[n] = s
        for m in range(s, len(divisors), s):
            divisors[m].append(s)

    first = []
    survivors = []
    for n in range(2, limit + 1):
        p = largest[n]
        m = n // p
        ds = divisors[m]
        base = lcm(*(s + 1 for s in ds))

        def passes(r):
            modulus = lcm(base, *(abs(r - s) for s in ds if s != r))
            return modulus % (p * r + 1) == 0

        if passes(m):
            first.append(n)
            if all(passes(r) for r in ds if r != m):
                survivors.append(n)
    return first, survivors


if __name__ == "__main__":
    first, survivors = scan(200_000)
    print(len(first), first[:10])
    print(len(survivors), survivors)
