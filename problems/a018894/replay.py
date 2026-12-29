"""Cross-check every row directly, without the prefix search or its normalization."""

import csv
import hashlib
import math
import sys
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sieve = bytearray([1])*77154
    for p in range(2, 278):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    primes = [p for p in range(2, 77154) if sieve[p]]
    assert len(primes) == 7580
    powers = [17, 10, 7, 6] + [4]*4 + [3]*7 + [2]*44 + [1]*7521
    assert len(powers) == len(primes)
    number = math.prod(p**e for p, e in zip(primes, powers))
    sys.set_int_max_str_digits(40000)
    assert hashlib.sha256(str(number).encode()).hexdigest() == (
        "ac00036f15444744e8fbe4e46e5365c41f78e6cccf9315b5d8a0cf9cd554e9db"
    )

    def local(p, e):
        if not e:
            return 1, 1
        return (p**(e+1)-1)//(p-1), (p-1)*p**(e-1)

    def products(es):
        nums, dens = zip(*(local(p, e) for p, e in zip(primes, es)))
        return math.prod(nums), math.prod(dens)

    top, bottom = products(powers)
    with Path(__file__).with_name("obstructions.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 36
    start = 0
    for row in rows:
        first, last, k, extra = map(int, row.values())
        assert primes[start] == first
        end = primes.index(last)+1
        assert start < end <= k <= len(primes)
        r = math.prod(primes[:k])*extra
        assert r*last < number
        es = [1]*k
        for j in range(k):
            while extra % primes[j] == 0:
                extra //= primes[j]
                es[j] += 1
            if extra == 1:
                break
        assert extra == 1
        assert math.prod(p**e for p, e in zip(primes, es)) == r
        a, b = products(es)
        left, right = a*bottom, b*top
        for j in range(start, end):
            p, e = primes[j], powers[j]
            x, y = local(p, e)
            u, v = local(p, e-1)
            assert r % p == 0 and left*(v*x) > right*(u*y)
        start = end
    assert start == 7580
    print("Direct arithmetic verified all 7580 inequalities and divisibilities")


if __name__ == "__main__":
    main()
