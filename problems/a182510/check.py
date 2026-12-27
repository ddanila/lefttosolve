"""Cross-check the row with the original recurrence and the weighted sum."""
from array import array


def sequence(last):
    a = array("q", [0, 1])
    for n in range(2, last + 1):
        a.append((a[-1] ^ n) - a[-2])
    return a


def weight(a, k):
    response = (0, 1, 1, 0, -1, -1)

    def contribution(bit, length):
        mask = 1 << bit
        return sum(
            response[-(i % 6)] * (-1 if a[i] & mask else 1)
            for i in range(length)
            if (i + 1) & mask
        )

    length = 3 << k
    full = sum(contribution(bit, 6 << bit) for bit in range(k))
    return full + 2 * contribution(k, length) + 4 * contribution(k + 1, length)


def check(k, a):
    m = 1 << k
    p = 3 * m
    assert a[p] % m == 0 and (a[p + 1] - a[1]) % m == 0
    quotient = a[p] // m
    r = quotient % 8
    s = ((a[p + 1] - a[1]) // m) % 8
    x, y = r, s
    for j in range(p):
        u, v = a[j + 1] // m, (j + 2) // m
        x1 = (u + y) % 8
        mask = (v + 3) % 8
        difference = ((x1 ^ mask) - x1) - (((u % 8) ^ v) - u % 8)
        x, y = y, y - x + difference
    predicted = 2 * quotient + x - r
    assert a[2 * p] == predicted * m
    assert predicted == weight(a, k + 1)
    print(f"k={k}, seeds=({r}, {s}), weight={predicted}, a({2*p})={a[2*p]}")
    return predicted


if __name__ == "__main__":
    values = sequence(6 << 18)
    for k in (16, 17, 18):
        check(k, values)
