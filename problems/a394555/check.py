"""Small independent checks of the row sum, sieve and lift filter."""
from math import gcd, isqrt

from lift import candidates, total, witness


def direct(p, q, a, b):
    x = p**(a-1)*q**(b-1)
    s, i = 0, 1
    while i <= x:
        j = i
        while j <= x:
            s += j
            j *= q
        i *= p
    r = s
    while (d := gcd(r, p*q)) > 1:
        r //= d
    return s, r == 1


def check(p, a, b, digits):
    possible = set(candidates(p, a, b, digits))
    count = hits = 0
    for q in range(p+1, p**digits):
        if any(q % d == 0 for d in range(2, isqrt(q)+1)):
            continue
        s, ok = direct(p, q, a, b)
        if s != total(p, q, a, b) or ok != witness(p, q, a, b) or (ok and q not in possible):
            raise ValueError((p, q, a, b))
        count += 1
        hits += ok
    return count, hits


if __name__ == '__main__':
    results = [check(p, a, b, digits) for p, digits in [(2, 13), (3, 8), (5, 6), (7, 5)]
               for a, b in [(2, 2), (6, 4), (4, 6), (6, 15)]]
    print(sum(n for n, _ in results), "cases,", sum(h for _, h in results), "hits")
