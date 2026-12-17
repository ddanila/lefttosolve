"""Enumerate every (p-1)st root of unity modulo p^n, up to sign."""


def check(limit, depth):
    best = [None] * (depth + 1)
    count = 0
    for p in range(5, limit + 1, 2):
        if any(p % d == 0 for d in range(3, p, 2)):
            continue
        g = next(a for a in range(2, p) if
                 len({pow(a, i, p) for i in range(p - 1)}) == p - 1)
        root = g
        modulus = p
        for n in range(2, depth + 1):
            modulus *= p
            root = pow(root, p, modulus)
            if n < 4:
                continue
            assert root % p == g and pow(root, p - 1, modulus) == 1
            r = 1
            low = modulus
            for _ in range((p - 1) // 2):
                b = min(r, modulus - r)
                if b <= p:
                    b = modulus - b
                if b < low:
                    low = b
                r = r * root % modulus
            assert r == modulus - 1 and p < low and pow(low, p - 1, modulus) == 1
            if best[n] is None or (low, p) < best[n]:
                best[n] = low, p
            count += (p - 1) // 2
    for n in range(4, depth + 1):
        b, p = best[n]
        print(n, 3**n - 1, b, p)
        assert b > 3**n - 1
    print("pairs", count)


if __name__ == "__main__":
    check(2000, 100)
