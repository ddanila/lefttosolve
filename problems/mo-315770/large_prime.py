"""Cross-check the large-prime obstruction by direct denominator cancellation."""
from math import isqrt


def check(limit):
    prime = bytearray([1]) * (limit + 2)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit + 1) + 1):
        if prime[p]:
            for multiple in range(p * p, limit + 2, p):
                prime[multiple] = 0

    tested = survivors = 0
    for q in range(3, limit + 2):
        if not prime[q]:
            continue
        for total in range(q, min(limit + 1, (q**3 - 1) // 3) + 1, q):
            n = total - 1
            tested += 1
            # Every shifted denominator divisible by q has the form k*q.
            # For large q the complementary divisor is at least q+1.
            terms = [total // q]
            for k in range(1, (n // (q + 1) + 1) // q + 1):
                if n % (k * q - 1) == 0:
                    terms.append(k)
            assert len(terms) <= 2
            cancels = all(k % q for k in terms) and sum(pow(k, -1, q) for k in terms) % q == 0
            x = (1 + isqrt(1 + 8 * total)) // 4
            assert cancels == (x % q == 0 and x * (2 * x - 1) == total), (n, q, terms)
            survivors += cancels
    print(f"{tested} (n, q) pairs, {survivors} local cancellations")


if __name__ == "__main__":
    check(1_000_000)
