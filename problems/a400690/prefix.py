"""Check the small starts excluded from the A400690 R2 search."""
from math import isqrt

limit = 6 * (1_000_000 + 19) + 1
prime = bytearray(b"\1") * (limit + 1)
prime[:2] = b"\0\0"
for p in range(2, isqrt(limit) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((limit - p*p) // p + 1)

run = best = 0
for z in range(1_000_019, 0, -1):
    run = run + 1 if prime[6*z - 1] or prime[6*z + 1] else 0
    if z <= 1_000_000 and 2 <= z % 35 <= 14:
        best = max(best, run)
        if run >= 20:
            raise ValueError(f"witness at {z}")
print("Longest occupied prefix in the tested range:", best)
