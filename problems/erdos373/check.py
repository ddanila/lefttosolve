"""Check the first 129 factorials against Hickerson's list with integer arithmetic."""

from math import factorial, gcd

TOP = 128
FACT = [factorial(i) for i in range(TOP + 1)]
EXPECTED = {(9, (7, 3, 3, 2)), (10, (7, 6)), (10, (7, 5, 3)), (16, (14, 5, 2))}


def choices(rem, top):
    """Generate decreasing lists with repeats allowed and factorial product rem."""
    if rem == 1:
        yield ()
        return
    # Every remaining prime must divide top! because all indices are at most top.
    rest = rem
    while rest > 1:
        g = gcd(rest, FACT[top])
        if g == 1:
            return
        rest //= g
    for i in range(2, top + 1):
        q, r = divmod(rem, FACT[i])
        if r:
            break  # i! also divides all the later candidate factorials.
        for tail in choices(q, i):
            yield (i,) + tail


def main():
    # For 0 and 1 the strict inequality on the head fails even on [].
    assert all(not 0 < max(0, n - 1) for n in (0, 1))
    found = [(n, v) for n in range(2, TOP + 1) for v in choices(FACT[n], n - 2)]
    if set(found) != EXPECTED or len(found) != len(EXPECTED):
        raise ValueError(found)
    print(f"n = 0..{TOP}", *sorted(found), sep="\n")


if __name__ == "__main__":
    main()
