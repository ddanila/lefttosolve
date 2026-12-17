"""Exact bounds for an increasing prime prefix and a final prime power."""
from collections import Counter
from fractions import Fraction
from itertools import count
from math import isqrt


def primes_after(q):
    for p in count(q + 1):
        if all(p % i for i in range(2, isqrt(p) + 1)):
            yield p


def shifted(divisors):
    return sum(Fraction(1, d + 1) for d in divisors)


def check(prefix, divisors, remaining, stats):
    """The first primes are simple. Only the last may have any exponent."""
    s = shifted(divisors)
    mass = Fraction(sum(divisors), max(divisors))
    last = prefix[-1] if prefix else 1
    if remaining > 1:
        for p in primes_after(last):
            # All remaining primes are at least p.
            if s + mass * (Fraction(p, p - 1) ** remaining - 1) <= int(s) + 1:
                stats['cutoffs'] += 1
                return
            check(prefix + (p,), divisors + [d * p for d in divisors],
                  remaining - 1, stats)
        return

    # For any possible integer z, mass/(z-s) lies in (p-1,p+1].
    # The prefix is nonempty, so the upper endpoint is strict too.
    assert last > 1
    for z in range(int(s) + 1, int(s + mass / last) + 1):
        center = int(mass / (z - s))
        for p in (center, center + 1):
            if p <= last or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
                continue
            stats['candidates'] += 1
            total = s
            for a in range(1, 21):
                power = p ** a
                total += shifted([d * power for d in divisors])
                stats['layers'] += 1
                if total == z:
                    raise ArithmeticError((prefix, p, a, total))
                if total > z or total + mass / (power * (p - 1)) <= z:
                    stats['max_exponent'] = max(stats['max_exponent'], a)
                    break
            else:
                raise RuntimeError(('unresolved tail', prefix, p, z))


if __name__ == '__main__':
    counts = Counter()
    check((), [1], 5, counts)
    print(dict(counts))
