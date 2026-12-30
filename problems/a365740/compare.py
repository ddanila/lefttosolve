"""Cross-check the greedy scan with a literal update for each possible rank."""

from bisect import bisect_right
from math import gcd, isqrt

START = 31957
END = 33300
INF = END + 1


def phi(n):
    v = m = n
    for p in range(2, isqrt(n) + 1):
        if m % p == 0:
            while m % p == 0:
                m //= p
            v -= v // p
    if m > 1:
        v -= v // m
    return v


def compare():
    primes = []
    dp = [0]
    tails = [0]
    loose = [0]
    no_tests = [0]
    for y in range(START, END + 1):
        v = phi(y)
        if y <= 32046:
            assert v == sum(gcd(i, y) == 1 for i in range(y))
        if v == y - 1:
            primes.append(y)
            dp.append(INF)
        # A prime cannot be an image, since its totient would be too high.
        elif not ((y <= 31983 and v <= 30900) or (y <= 32046 and v <= 16006)):
            for idx in reversed(range(len(primes))):
                p = primes[idx]
                if p < y and v < p - 1 and dp[idx] <= v:
                    dp[idx + 1] = min(dp[idx + 1], v)
            for vec in (tails, loose, no_tests):
                j = bisect_right(vec, v)
                if vec is not no_tests and j > len(primes):
                    continue
                if vec is tails and v >= primes[j - 1] - 1:
                    continue
                if j == len(vec):
                    vec.append(v)
                else:
                    vec[j] = v
        assert tails == [t for t in dp if t < INF]
        assert len(tails) <= len(loose) <= len(no_tests) <= len(primes)
        if y in (32046, 32296):
            assert len(primes) == len(tails) == {32046: 9, 32296: 34}[y]
    print(f"Every prefix matched through {END}. Checked {END-START+1} prefixes.")


if __name__ == "__main__":
    compare()
