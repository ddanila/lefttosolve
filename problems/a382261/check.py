"""Check strict nesting for a finite golden-ratio prime chain using only integers."""
from math import isqrt


def check():
    chain = [5, 17, 101, 1753, 177239]
    for p in chain:
        assert p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    # Consecutive Fibonacci ratios bracket the positive root of x² - x - 1.
    a, b, d = 17711, 10946, 28657
    assert a*a < a*b + b*b and d*d > d*a + a*a
    for p, q in zip(chain, chain[1:]):
        assert p**d < q**a
        assert (q + 1)**b < (p + 1)**a
    print('Verified strict nesting for', chain)


if __name__ == '__main__':
    check()
