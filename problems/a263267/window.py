"""Find the greatest common ancestor of one square interval in A263267."""

from argparse import ArgumentParser
from array import array
from math import isqrt


def window(r):
    """Return (forced vertex, depth) for all starts r² through (r+1)²−1."""
    if r < 1:
        raise ValueError("r must be positive")
    lo, end = r * r, (r + 1) ** 2
    # Pair each divisor with its complement. Squares have one unpaired divisor.
    tau = array("I", [0]) * end
    for d in range(1, isqrt(end - 1) + 1):
        tau[d * d] += 1
        for n in range(d * (d + 1), end, d):
            tau[n] += 2

    # Each start contributes one unit. Parents are strictly smaller, so
    # by the time x is visited, all contributions from above have arrived.
    mass = array("I", [0]) * end
    for x in range(end - 1, 0, -1):
        mass[x] += int(x >= lo)
        if mass[x] == end - lo:
            break
        mass[x - tau[x]] += mass[x]
    else:
        x = 0

    depth, y = 0, x
    while y:
        y -= tau[y]
        depth += 1
    return x, depth


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int)
    args = parser.parse_args()
    print(window(args.r))
