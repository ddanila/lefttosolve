"""Upper bounds on products of sigma/phi with disjoint prime supports."""
from math import isqrt

LIMIT = 2_000_000
prime = bytearray(b"\1") * (LIMIT + 1)
prime[:2] = bytes(2)
for p in range(2, isqrt(LIMIT) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((LIMIT-p*p)//p + 1)

# Every local factor is strictly below (p/(p-1))^2.
# Round each multiplication upward to bound the complete product.
for b in (512, 1024, 2048):
    unit = 10**30
    upper = unit
    count = 0
    for p in range(2*b+1, LIMIT+1):
        if prime[p]:
            d = (p-1)**2
            old = upper
            upper = (upper*p*p+d-1)//d
            count += 1
            if upper >= 2*unit:
                print(b, count, p, old)
                break
    else:
        raise ValueError("Increase the sieve limit")
    assert count > 3*b
