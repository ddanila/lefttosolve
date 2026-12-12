"""Reproduce the greedy sequence and measure the overlap needed for growth."""
from collections import Counter
from math import gcd
from subprocess import Popen, PIPE


def divisors(n, process):
    print(n, file=process.stdin, flush=True)
    label, *primes = process.stdout.readline().split()
    assert label == f"{n}:"
    values = [1]
    for p, exponent in Counter(map(int, primes)).items():
        old = values.copy()
        for e in range(1, exponent + 1):
            values.extend(d * p**e for d in old)
    assert max(values) == n
    return values


def sample(stop, process):
    total = 2
    previous = 1
    used = set()
    missing = 1
    large = high = 0
    mass = 0.0
    nested_mass = 0.0
    nested = 0
    exceptional = 0
    prefix = [1,3,2,4,6,9,27,18,8,5,17,34,68,12,24,10,25,11,13,23,7,47,94,235,15]
    for i in range(1, stop+1):
        d = min(x for x in divisors(total, process) if x not in used)
        if i <= len(prefix):
            assert d == prefix[i-1]
        assert total % d == 0
        used.add(d)
        while missing in used:
            missing += 1
        g = gcd(d, previous)
        large += g > 3
        high += d * previous > 3 * total
        weight = 3 if d % 3 == 0 else (2 if d % 2 == 0 else 1)
        if i > 1 and d * previous > weight * total:
            exceptional += 1
            mass += previous / (total - previous)
            if d % previous == 0:
                nested += 1
                nested_mass += previous / (total - previous)
        assert d * previous <= g * total
        total += d
        previous = d
        if i in (100, 1000, 10000, stop):
            print(i, total, missing, large, high, exceptional, round(mass, 4), nested, round(nested_mass, 4), flush=True)

if __name__ == "__main__":
    with Popen(["stdbuf", "-oL", "factor"], stdin=PIPE, stdout=PIPE, text=True) as proc:
        sample(20000, proc)
