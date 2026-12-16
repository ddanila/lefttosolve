"""Cross-check the Wilson classes against factorial division for small shifts."""
from math import factorial, gcd

for j in range(2, 9):
    F = factorial(j)
    sign = (-1)**(j + 1)
    good = set()
    units = 0
    for a in range(1, F, 2):
        if gcd(a, F) != 1:
            continue
        units += 2
        t = -sign * pow(a, -1, F) % F
        assert t % 2 == 1
        for b in (a, a + F):
            r, rem = divmod(sign + t*b, F)
            assert rem == 0
            if r % 2:
                good.add(b)
    assert 2*len(good) == units
    for p in range(2*j+2, 1000):
        if any(p % d == 0 for d in range(2, p)):
            continue
        n = p-j-1
        assert (p % (2*F) in good) == bool((factorial(n)//p) % 2)
    print(j, len(good), units)
