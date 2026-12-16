"""Find progression starts avoiding all divisors with period dividing lcm(1,...,B)."""
from math import gcd, lcm
import sys

bound = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
period = lcm(*range(1, bound + 1))
print("period", period)
# Reject early if a small prime of admissible order divides either sign.
sieve = 1
for q in range(3, 5000, 2):
    if pow(2, period, q) == 1:
        sieve = lcm(q, sieve)
for n in (37, 41, 51, 53, 57, 61, 63, 73, 74, 75):
    for k in range(1, 20000):
        if n == 75 and k % 2 == 0:
            continue  # 225 * 2^k is a square
        d = (3 * n << k) ** 2 - 1
        if gcd(d, sieve) == 1 and gcd(d, pow(2, period, d) - 1) == 1:
            print(n, k, flush=True)
            break
    else:
        raise ValueError(f"No start below 20000 for {n}")
