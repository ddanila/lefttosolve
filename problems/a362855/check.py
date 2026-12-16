"""Check complementary squarefree terms and counts for A362855."""
from collections import Counter
from math import gcd, prod


def factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def check(limit):
    seen = {1, 2, 3}
    previous, x = 2, 3
    mex = 4
    product, largest = 6, 3
    visits = Counter()
    start_mex = mex
    debuts = tests = bounds = 0
    active = [2, 3]
    forced = 1
    counts = returns = outside = 0
    for i in range(4, limit+1):
        c = gcd(product, x)
        k = product // c
        if i <= 10000:
            assert k == prod(p for p in factors(previous) if x % p)
        visits[k] += 1
        if k % largest:
            assert (visits[k] == 1) == (x == c)
        d = 1
        while k*d in seen:
            d += 1
        if k % largest == 0 and largest >= 5:
            assert sum(gcd(j, c) == 1 for j in range(1, d)) <= x // c
            bounds += 1
        y = k*d
        assert y % forced == 0
        forced = 1
        q = next((p for p in reversed(active) if k % p == 0), 1)
        for p in active:
            if p >= q:
                break
            if x % p:
                continue
            assert d-1 <= (d-1)//p + x//p
            counts += 1
            outside += k % largest != 0
            if x//p + 1 < p:
                assert d <= x//p + 1 and y % p
                if i < limit:
                    forced = p
                    returns += 1
        seen.add(y)
        while mex in seen:
            mex += 1
        if d > 1 and gcd(d, product) == 1:
            assert list(factors(d)) == [d] and d > largest
            if largest > start_mex:
                # The debuting y contains d, so cannot equal start_mex.
                divisors = [r for r in range(1, start_mex+1)
                            if start_mex % r == 0 and product % r == 0]
                assert (start_mex in seen) == any(product//r in seen for r in divisors)
                tests += 1
            if k % largest == 0:
                assert x > c
            debuts += 1
            product *= d
            active.append(d)
            largest = d
            visits.clear()
            start_mex = mex
        previous, x = x, y
    print("prime tests, forced returns, tests without largest prime in controller:", counts, returns, outside)
    print(limit, debuts, tests, bounds, largest, mex)


if __name__ == '__main__':
    check(2_500_000)
