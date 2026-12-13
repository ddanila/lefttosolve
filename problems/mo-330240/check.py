"""Finite checks for the Drinfeld correspondences of Monsky Example 2."""

from itertools import product

N = 512
mask = (1 << N) - 1


def fm(a, b):
    # 0,1,w,w^2 with w^3=1. The integer codes add by XOR.
    if not a or not b:
        return 0
    return 1 + (a + b - 2) % 3


def sq(a):
    return fm(a, a)


def right(lam):
    # Monic right factors of lambda(tau^2) at the special fiber.
    d = lam.bit_length() - 1
    for a in product(range(4), repeat=d):
        if not a[0]:
            continue
        p = [(lam >> (i // 2)) & 1 if i % 2 == 0 else 0 for i in range(2 * d + 1)]
        for i in range(d, -1, -1):
            h = p[d + i]
            for j, v in enumerate(a):
                p[i + j] ^= fm(h, sq(v) if i % 2 else v)
        if not any(p[:d]):
            yield a + (1,)


def lift(a):
    # Solve the intertwining identity one g-coefficient at a time.
    f = [[v] + [0] * N for v in a]
    z = [0] * (N + 1)
    for n in range(1, N):
        v = int(n == 1)
        for j in range(1, n):
            v ^= fm(f[0][j], z[n - j])
        z[n] = fm(v, sq(a[0]))
        for i in range(len(a) - 1):
            v = f[i][n // 4] if n % 4 == 0 else 0
            k = n - (2 << (i))
            if k >= 0:
                v ^= f[i + 1][k]
            for j in range((n - 1) // 2 + 1):
                v ^= fm(z[n - 2 * j], sq(f[i + 1][j]))
            f[i][n] = v
    return z, f


def mat(lam):
    # Columns of the sum of substitutions, packed with low degree first.
    M = [0] * N
    W = [0] * N
    lines = list(right(lam))
    assert len(lines) == 1 + (1 << (lam.bit_length() - 1))
    for a in lines:
        z, f = lift(a)
        assert all(z[2 * j + 1] == sq(f[0][j]) for j in range(N // 2)), a

        # successive powers
        h, k = 1, 0
        for i in range(N):
            M[i] ^= h
            W[i] ^= k
            u = v = 0
            for j, w in enumerate(z[: N - i]):
                if w == 1:
                    u ^= h << j
                    v ^= k << j
                if w == 2:
                    u ^= k << j
                    v ^= (h ^ k) << j
                if w == 3:
                    u ^= (h ^ k) << j
                    v ^= h << j
            h, k = u & mask, v & mask
    assert not any(W)
    return M


def apply(A, x):
    y = 0
    while x:
        y ^= A[(x & -x).bit_length() - 1]
        x &= x - 1
    return y


def mul(A, B):
    return [apply(A, v) for v in B]


def val(v):
    return (v & -v).bit_length() - 1 if v else N


def ker(A):
    # Track domain combinations while clearing lowest pivots.
    P = {}
    L = []
    for i, h in reversed(list(enumerate(A))):
        x = 1 << i
        while h:
            v = val(h)
            if v not in P:
                P[v] = (x, h)
                break
            a, b = P[v]
            x ^= a
            h ^= b
        if not h:
            L.append(x)
    return L[::-1]


def rank(rows):
    # Independent elimination from highest pivots.
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def times(x, y):
    p = [0] * N
    for j, u in enumerate(x):
        if u:
            for i, v in enumerate(y[: N - j]):
                if v:
                    p[i + j] ^= fm(u, v)
    return p


def newton(lam):
    # Entry i lists the g-exponents in the coefficient of Z^(degree-i).
    terms = {
        7: [[0], [4], [2], [3], [], [5]],
        11: [[0], [8], [], [3, 6], [], [], [6], [], [], [9]],
        13: [[0], [8], [4], [3], [], [7], [6], [], [], [9]],
    }[lam]
    degree = len(terms) - 1
    assert N > degree * (1 + 4 ** (lam.bit_length() - 2))
    P = [[1] + [0] * (N - 1)]
    for a in right(lam):
        z, _ = lift(a)
        P.append([0] * N)
        for i in range(len(P) - 1, 0, -1):
            P[i] = [x ^ y for x, y in zip(P[i], times(z, P[i - 1]))]

    for row, exps in zip(P, terms, strict=True):
        assert row == [int(i in exps) for i in range(N)]
    # Compute columns from the displayed polynomials over F2 alone.
    powers = [1]
    for n in range(1, N):
        v = 0
        for i in range(1, min(n, degree) + 1):
            if i == n and n % 2 == 0:
                continue
            for j in terms[i]:
                v ^= powers[n - i] << j
        powers.append(v & mask)
    return powers


def check():
    U = mat(3)
    # Newton sums of the three roots, computed independently over F2.
    cols = [1, 4, 16]
    for j in range(3, N):
        cols.append(((cols[-1] << 2) ^ (cols[-3] << 3)) & mask)
    assert cols == U
    # Compare each dual column directly with the problem's recurrence.
    rows = [0, 0, 1, 2]
    for j in range(4, (N + 3) // 3):
        rows.append((rows[-4] << 4) ^ (rows[-3] << 2) ^ (rows[-2] << 1))
    for k in range((N - 2) // 3):
        expected = sum(((row >> k) & 1) << (3 * n) for n, row in enumerate(rows))
        assert U[3 * k + 2] << 2 & mask == expected & mask
    K = ker(U)
    assert len(K) == N - rank(U) == rank(K) == 55
    assert all(not apply(U, x) for x in K)
    ops = [U]
    images = []
    for lam in [7, 11, 13, 19, 25, 31]:
        W = mat(lam)
        assert all(mul(X, W) == mul(W, X) for X in ops)
        ops.append(W)
        images.append(mul(W, K))
    assert [rank(Y) for Y in images] == [13, 5, 5, 0, 1, 0]
    assert rank(images[0] + images[1]) == 15
    assert rank([a ^ b for a, b in zip(images[1], images[2])]) == 1
    # The only nonzero product here is the square of the degree-two operator.
    assert mul(ops[1], images[0]) == images[4]
    assert all(not any(mul(W, Y)) for W in ops[2:] for Y in images)
    for lam, matrix in zip([7, 11, 13], ops[1:]):
        assert matrix == newton(lam)
    print(f"precision {N}, kernel dimension {len(K)}")
    print("ranks", [rank(Y) for Y in images])
    print("joint image dimension", rank(images[0] + images[1]))


if __name__ == "__main__":
    check()
