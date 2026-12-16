"""Test for two distinct admissible first pairs using exact integer bitsets."""
from math import isqrt


def check(limit):
    # Bit j records whether j is a sum of two squares.
    squares = sum(1 << (i * i) for i in range(isqrt(limit) + 1))
    tails = 0
    for i in range(isqrt(limit) + 1):
        tails |= squares << (i * i)
    mask = (1 << (limit + 1)) - 1
    tails &= mask
    # Clear all multiples of 16 and the already certified small inputs.
    multiples = ((1 << (16 * (limit // 16 + 1))) - 1) // 65535
    target = mask & ~multiples & ~((1 << 633) - 1)
    pairs = []
    for y in range(isqrt(limit) + 1):
        for root in range(isqrt(24 * y + isqrt(limit - y * y)) + 1):
            x = root * root - 24 * y
            if x >= 0:
                pairs.append((x * x + y * y, x, y))
    once = twice = 0
    for i, (offset, x, y) in enumerate(sorted(pairs), 1):
        # The same offset may arise from different pairs. Keep both.
        hits = (tails << offset) & target
        twice |= hits & once
        once |= hits
        if twice == target:
            print(f'{target.bit_count()} inputs through {limit} covered by '
                  f'{i} pairs through ({x}, {y}), offset {offset}')
            return
    missing = target & ~twice
    raise AssertionError(f'First uncovered input {(missing & -missing).bit_length() - 1}')


if __name__ == '__main__':
    check(1_000_000)
