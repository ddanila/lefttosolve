"""Cross-check rectangle tilings by filling the first uncovered cell."""


import sys
from pathlib import Path


def count_tilings(n):
    full = (1 << (n*n)) - 1
    placements = []
    for row in range(n):
        for col in range(n):
            anchored = []
            for width in range(1, n-col+1):
                stripe = ((1 << width)-1) << (n*row+col)
                mask = 0
                for height in range(1, n-row+1):
                    mask |= stripe << (n*(height-1))
                    shape = (min(width, height), max(width, height))
                    anchored.append((mask, shape))
            placements.append(anchored)

    answers = set()

    def fill(occupied, shapes):
        remaining = full ^ occupied
        if remaining == 0:
            if len(shapes) == 4:
                answers.add(frozenset(shapes))
            return
        if len(shapes) == 4:
            return
        first = (remaining & -remaining).bit_length()-1
        for mask, shape in placements[first]:
            if mask & occupied or shape in shapes:
                continue
            if len(shapes) == 3 and mask != remaining:
                continue
            fill(occupied | mask, (*shapes, shape))

    fill(0, ())
    return len(answers)


def conjectured(n):
    scaled = (
        -720 + 1421*n - 840*n*n + 139*n**3 - 36*(n//4)
        + (-144+96*n)*(n//3) + (-486+522*n-108*n*n)*(n//2)
        - 36*((n+1)//4) + (-96+48*n)*((n+1)//3)
    )
    assert scaled % 144 == 0
    return scaled // 144


def verify_bfile(path):
    terms = {0: 0}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            n, value = map(int, line.split())
            terms[n] = value

    # Q(x)A(x) = P(x), with the offset-one series indexed by x^n.
    denominator = [1, 1, -1, -3, -3, 1, 4, 4, 1, -3, -3, -1, 1, 1]
    numerator = [0]*4 + [3, 18, 47, 86, 105, 107, 77, 45, 17, 5]
    for n in range(max(terms)+1):
        if n > 0:
            assert terms[n] == conjectured(n), n
        coefficient = sum(q*terms[n-k] for k, q in enumerate(denominator) if k <= n)
        assert coefficient == (numerator[n] if n < len(numerator) else 0), n
    for n in range(1, (max(terms)-3)//6+1):
        assert terms[6*n+3] == terms[6*n-3] - 3*terms[6*n-1] + 3*terms[6*n+1] + 30
    print("Verified generating function, closed form and sparse recurrence on the b-file.")


def main():
    expected = [0, 0, 0, 3, 15, 35, 75, 119, 210, 289]
    for n, published in enumerate(expected, 1):
        actual = count_tilings(n)
        assert actual == published == conjectured(n), (n, actual, published)
    print(f"All {len(expected)} rectangle-tiling counts match the published formula.")


if __name__ == "__main__":
    main()
    if len(sys.argv) == 2:
        verify_bfile(sys.argv[1])
