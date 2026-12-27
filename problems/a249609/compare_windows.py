"""Compare every column-24 window in a Lean proof with check24.cpp output."""
import math
import re
import sys
from pathlib import Path


def main():
    proof = Path(sys.argv[1]).read_text()
    window = 1 << 26
    period = 10609137000
    divisor = 147926426347074375
    assert divisor * 2**22 == math.factorial(24)
    assert pow(2, period, divisor) == 1
    assert f"with_table 35 23 {window} {divisor} 24 {period}" in proof

    triples = [
        tuple(map(int, row))
        for row in re.findall(r"\((\d+), (\d+), ([01])\)", proof)
    ]
    blocks = re.findall(
        r"refine certify24 \((\d+) \+ 30618000\*(\d+)\)\s+\[([01, ]+)\]", proof
    )
    counts = [line.split() for line in sys.stdin if line.strip()]
    assert len(counts) == len(blocks) > 0
    assert len({int(row[0]) for row in counts}) == len(counts)
    rebuild = []
    ones = 0
    for (offset, j, bits), (ref_j, r, count, parities) in zip(blocks, counts):
        assert j == ref_j and int(r) == int(offset) + 30618000 * int(j)
        assert int(count) % 2 == 0
        assert bits.replace(", ", "") == parities
        ones += int(count)
        width = min(int(r) - 90, 2 * period - (int(r) - 90))
        assert len(parities) == (width + window - 1) // window
        for bit in parities:
            rebuild.append((int(r), width, int(bit)))
            width -= window
    assert triples == rebuild
    print(f"{len(counts)} cases, {len(triples)} windows, {ones:,} ones, all counts even")


if __name__ == "__main__":
    main()
