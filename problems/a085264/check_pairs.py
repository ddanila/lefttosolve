"""Small direct checks and a finite prime-square sample for A085264."""
from math import gcd, isqrt

limit = 10000
squarefree = bytearray([1]) * (2*limit + 1)
for d in range(2, isqrt(2*limit) + 1):
    for n in range(d*d, 2*limit + 1, d*d):
        squarefree[n] = 0


def pairs(m):
    return sum(squarefree[r] and squarefree[2*m-r] and gcd(r, m) == 1
               for r in range(1, m, 2))


for m in range(1, isqrt(2*limit)+1):
    assert pairs(m) == sum(squarefree[m*m-k*k] for k in range(1, m))

hits = {pairs(p) for p in range(3, limit+1, 2)
        if all(p % d for d in range(2, isqrt(p)+1))}
print(len(hits), min(hits), max(hits))
print('Missing levels from 101 through 120:', sorted(set(range(101,121))-hits))
