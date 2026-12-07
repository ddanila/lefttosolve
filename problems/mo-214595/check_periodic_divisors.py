"""Verify the additional periodic divisors and compare the two covers."""

from math import isqrt, lcm

ORIGINAL = (
    (10, 5), (8, 1), (36, 3), (54, 21), (21, 18), (180, 159), (54, 3),
    (140, 41), (135, 54), (84, 33), (36, 33), (420, 129), (45, 39),
    (420, 297), (105, 66), (540, 369), (84, 63), (378, 141), (504, 405),
    (140, 47),
)

# Period, residue, prime divisor, offset in {1, 3, 7, 9}.
ADDITIONAL = (
    (150, 27, 14057, 7),
    (100, 19, 751, 7),
    (672, 435, 6287, 7),
    (300, 297, 2251, 7),
    (1584, 1563, 535709, 9),
    (3960, 3003, 2547757, 3),
    (5040, 2607, 72764317, 3),
    (770, 293, 290959, 3),
    (770, 503, 543307, 3),
    (1540, 671, 208121, 7),
    (220, 161, 455401, 7),
    (4620, 1983, 38678641, 9),
    (924, 597, 111121, 3),
    (198, 165, 2389, 7),
    (1980, 441, 146669, 9),
    (3360, 2781, 82219, 7),
    (2640, 2019, 3943633, 9),
    (6930, 3069, 341227, 3),
    (6160, 2623, 1236757, 3),
    (5600, 3011, 224501, 9),
    (1980, 417, 1318901, 9),
    (23100, 15003, 41682323, 7),
    (5940, 3717, 2813131, 3),
    (41580, 40407, 21241421, 9),
    (9900, 3501, 48540601, 9),
    (15400, 9037, 1571209, 9),
    (20790, 14427, 1284053, 9),
)


def main():
    for period, residue, prime, offset in ADDITIONAL:
        assert period > 0 and 0 <= residue < period
        assert offset in (1, 3, 7, 9) and 5 < prime <= 100_000_000
        assert all(prime % factor for factor in range(2, isqrt(prime) + 1))
        tail = ((prime - 1) & (1 - prime)).bit_length() - 1
        assert tail <= 512
        representative = tail + (residue - tail) % period
        value = pow(10, pow(2, representative, prime - 1), prime)
        assert (value + offset) % prime == 0
        assert pow(value, pow(2, period, prime - 1), prime) == value

    period = lcm(15120, *(row[0] for row in ADDITIONAL))
    survivors = {
        r for r in range(3, period, 6)
        if all(r % step != residue for step, residue in ORIGINAL)
    }
    before = len(survivors)
    for step, residue, _, _ in ADDITIONAL:
        survivors.difference_update(range(residue, period, step))
    assert (period, before, len(survivors)) == (1_663_200, 47_300, 39_051)
    print(f"{before:,} → {len(survivors):,} surviving classes modulo {period:,}")


if __name__ == "__main__":
    main()
