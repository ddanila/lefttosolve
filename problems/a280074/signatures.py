"""Generate exact prime-power constraints for signatures.cpp on stdout."""
from itertools import count, islice
from math import isqrt, prod
import sys

X = 15629706728408103441368
LIMIT = (X + 7)**8


def primes():
    for n in count(2):
        if all(n % d for d in range(2, isqrt(n) + 1)):
            yield n


P = list(islice(primes(), 128))
layers = [[p for p in P for _ in range(1 + 7 // p**j)] for j in (1, 2, 3)]


def patterns(ps, cut, slack, cost=1, powers=()):
    if cost > slack:
        return
    if not ps:
        yield powers
        return
    p = ps[0]
    # cost is the numerator. Multiply slack by the denominator.
    for e in range(1 + sum(p < q for q in cut)):
        missing = [q for q in cut[e:] if p < q]
        yield from patterns(ps[1:], cut, slack * p**len(missing),
                            cost * prod(missing), powers + (p**e,))


def main():
    assert prod(layers[0][:128]) > LIMIT
    for c in range(1, 14):
        for b in range(1, 15 - c):
            for a in range(1, 16 - b - c):
                sizes = (8*(a+b+c), 8*(b+c), 8*c)
                low = prod(prod(row[:n]) for row, n in zip(layers, sizes))
                if low > LIMIT:
                    continue
                cut = [row[n] for row, n in zip(layers, sizes)]
                slack = LIMIT // low
                length = {(8, 1, 1): 12, (3, 1, 3): 10, (1, 2, 3): 10}.get((a, b, c))
                print(a, b, c, slack, file=sys.stderr)
                if length is None:
                    continue
                # Round the available ratio up, including for the final filter.
                for powers in patterns(P[1:length+1], cut, slack+1):
                    assert X < prod(powers) < 2**126
                    print(a, b, c, slack+1, *cut, length, *powers)


if __name__ == '__main__':
    main()
