"""Check the signed Stirling block and test it independently by EGF differentiation."""
from math import comb, isqrt


def stirling_rows(n):
    rows = [[1] + [0] * n]
    for _ in range(n):
        a = rows[-1]
        rows.append([0] + [j * a[j] - a[j-1] for j in range(1, n+1)])
    return rows


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


A = stirling_rows(6)


def apply_t(v):
    low, high = v
    return ([dot(row, low) for row in A],
            [dot(A[i+1], low) - dot(A[i][:-1], high) for i in range(6)])


def apply_u(v):
    w = apply_t(apply_t(v))
    return tuple([x-y for x, y in zip(a, b, strict=True)] for a, b in zip(w, v, strict=True))


def compose(v, modulus):
    # h = exp(v), h' = v' h. Return 1 - h in exponential coefficients.
    h = [1]
    for i in range(1, len(v)):
        h.append(sum(comb(i-1, j-1)*v[j]*h[i-j] for j in range(1, i+1)) % modulus)
    return [0] + [-x % modulus for x in h[1:]]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def main():
    v = ([0, 1, 0, 0, 0, 0, 0], [0]*6)
    for expected in ([2, -1, -1, 0, 3, 7], [0, 0, -2, 2, 27, 31], [0, 0, 0, 0, 28, 10]):
        v = apply_u(v)
        assert v[1] == expected
    assert apply_u(v) == ([0]*7, [0]*6)
    count = 0
    for p in (7, 11, 13, 17, 19, 23, 29, 31):
        v = [0, 1] + [0]*(p+4)
        for m in range(1, 2*p+1):
            v = compose(compose(v, p*p), p*p)
            for r, q in [(4, 28*m*m-3*m-7), (5, 10*m*m+63*m-31)]:
                assert (6*v[p+r] - m*q) % (p*p if m % p == 0 else p) == 0
                count += 1
    print(count, "EGF comparisons passed")
    for p, r, disc in [(1031, 4, 793), (1033, 5, 5209)]:
        assert prime(p) and pow(disc, (p-1)//2, p) == p-1
        assert not prime(p+r) and not prime(p+r-1)
        print("certified index", p+r)


if __name__ == "__main__":
    main()
