"""Independently scan the listed ternary classes by direct modular powers."""

from collections import Counter

PERIOD = 2 * 3**12
CLASSES = (
    2, 8, 186, 332, 992, 1260, 1644, 1878, 2454, 2456,
    3336, 3464, 3482, 5246, 6560, 6830, 6876, 7362, 7686, 8034,
    8120, 8664, 8682, 8966, 39368, 39390, 39492, 39606, 40826, 41042,
    41064, 41066, 41298, 41372, 41568, 42270, 42302, 42614, 43112, 43404,
    43904, 44732, 44930, 45810, 45926, 46070, 46086, 46190, 46196, 46712,
    47430, 47886, 78756, 78758, 78804, 78972, 78974, 79506, 79724, 79776,
    79778, 79922, 80192, 80214, 80376, 80378, 80432, 80576, 80664, 80934,
    81312, 81636, 82298, 82478, 82808, 83270, 83978, 83988, 84620, 85038,
    85058, 85236, 85308, 85556, 85608, 85824, 85868, 86102, 86418, 86420,
    86910, 87414, 87866, 118100, 118106, 118430, 118572, 118826, 119090, 119144,
    119358, 119576, 120282, 120548, 120584, 120678, 121562, 121580, 121898, 122174,
    122204, 122474,
)


def scan(lo, hi):
    """Check lo < n <= hi in every listed residue class."""
    assert len(set(CLASSES)) == len(CLASSES) == 112
    assert all(0 <= r < PERIOD for r in CLASSES)
    histogram = Counter()
    latest = (-1, 0)
    modulus = 3**64
    for residue in CLASSES:
        first = lo + 1 + (residue - lo - 1) % PERIOD
        for n in range(first, hi + 1, PERIOD):
            # Recompute the power separately for every exponent.
            value = pow(2, n, modulus)
            for position in range(64):
                value, digit = divmod(value, 3)
                if digit == 2:
                    histogram[position] += 1
                    latest = max(latest, (position, n))
                    break
            else:
                raise ValueError(f"No digit 2 among the low 64 digits at {n}")

    expected = sum((hi - r) // PERIOD - (lo - r) // PERIOD for r in CLASSES)
    assert histogram.total() == expected
    print(f"{lo} < n <= {hi} covers {expected:,} exponents")
    print(f"Latest first 2 at position {latest[0]} for n = {latest[1]}")
    print(sorted(histogram.items()))
    return expected, latest


if __name__ == "__main__":
    first, _ = scan(83_954_923_415, 94_415_276_618)
    second, _ = scan(94_415_276_618, 104_875_629_821)
    assert first + second == len(CLASSES) * 3**9
    print(f"Both halves cover {first + second:,} exponents")
