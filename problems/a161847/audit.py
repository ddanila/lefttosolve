"""Cross-check the prime window with a sieve and one-based prime ranks."""
from math import isqrt, log


def main():
    limit = 16_000_000
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((limit-p*p)//p + 1)
    prime = [2] + [n for n, flag in enumerate(flags) if flag]
    if prime[:6] != [2, 2, 3, 5, 7, 11] or prime[10**6] != 15_485_863:
        raise ValueError("Check sieve/rank convention")
    # Exponentiate the theta differences, so both comparisons use integers.
    count = 0
    for x in range(1, 257):
        prod, d = 1, 0
        for y in range(x, 257):
            if y > x and flags[y-1]:
                d += 1
                prod *= y-1
            if not x**d <= prod <= y**d:
                raise ValueError((x, y))
            if (prod == x**d) != (not any(flags[x+1:y])):
                raise ValueError(("left", x, y))
            if (prod == y**d) != (d == 0):
                raise ValueError(("right", x, y))
            count += 1
    print(f"Both equality tests on {count} intervals up to 256")

    # For 2^k <= n < 2^(k+1), use k/2 <= log n <= k+1.
    for n in range(2, 1001):
        k = n.bit_length() - 1
        x, p = prime[n*n], prime[n]
        y = x + 4*p
        if not (p*p <= 320*x*k and y*(k+1) <= 4000*p*p):
            raise ValueError((n, x, p))
    print("Both endpoint bounds verified for 2 <= n <= 1000")

    # Diagnostic samples for H3 and the sharper log and square estimates.
    # A finite prefix cannot certify any of the limits.
    print("n    n log(x)/(2p_n)     log(x/(2n² log n))    x log(n)/p_n²")
    for n in (10, 100, 1000):
        p = prime[n]
        x = prime[n*n]
        for z in (x, x + 4*p):
            a = n * log(z) / (2*p)
            b = log(z) - 2*log(n) - log(log(n)) - log(2)
            c = z * log(n) / p**2
            if abs(b - log(z / (2*n*n*log(n)))) > 1e-12:
                raise ValueError((n, z, b))
            print(f"{n:4} {a:12.8f} {b:19.8f} {c:20.8f}")


if __name__ == "__main__":
    main()
