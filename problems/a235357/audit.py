"""An independent check of the weighted totient bound for A235357."""
from math import gcd


LIMIT = 1500


def main():
    phi = [sum(gcd(i, j) == 1 for j in range(i)) for i in range(LIMIT)]
    equal = []
    count = 0
    for n in range(2, LIMIT + 1):
        for k in range(1, n):
            m, rem = divmod(8 * phi[k] + phi[n - k], 8)
            if rem:
                continue
            count += 1
            if not (2 <= m and n <= 2 + 30 * (m-1)**2 <= 2 * (8*m-7)**2):
                raise ValueError((n, k, m))
            if n == 2 + 30 * (m-1)**2:
                equal.append((n, k, m))
    if equal != [(32, 2, 2)]:
        raise ValueError(equal)
    print(f"n <= {LIMIT}, {count} integral triples, equality {equal}")


if __name__ == "__main__":
    main()
