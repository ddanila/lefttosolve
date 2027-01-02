"""Cross-check the Lean theorems with independent Python integer arithmetic."""
from math import gcd, isqrt

QUARTERS = {149: 0, 241: 0, 16843: 9598, 2124679: 342896,
            2946901: 0, 16467631: 0, 17613227: 0}
CUBIC = {16843: 0, 2124679: 0, 2946901: 1764750}


def quarter(n):
    return sum(pow(j, -2, n) for j in range(1, n // 4 + 1) if gcd(j, n) == 1) % n


def coefficient(p):
    # Pair i and p-i in the product for the binomial coefficient.
    m = p**4
    a = 1
    for i in range(1, (p+1)//2):
        a = a * (1 + 2*p*p * pow(i*(p-i), -1, m)) % m
    assert (a - 1) % p**3 == 0
    return (a - 1) // p**3


if __name__ == "__main__":
    for p, r in QUARTERS.items():
        assert all(p % i for i in range(2, isqrt(p) + 1))
        assert quarter(p) == r
        e = (-1)**(p//2) * r * pow(4, -1, p) % p
        print(p, "quarter", r, "Euler", e, flush=True)
        if p == 2124679:
            assert e == 2038955
        if p in CUBIC:
            c = coefficient(p)
            assert c == CUBIC[p]
            print(p, "cubic coefficient", c, flush=True)
    for k in range(1, 6):
        n = 149 * 7**k
        r = quarter(n)
        assert r % 7 != 0 and r % 149 == 0
        print(n, "composite quarter", r, flush=True)
