"""Check the A179967 closed form and generating function against an OEIS b-file."""

from fractions import Fraction
from pathlib import Path
import sys


NUMERATOR = (
    362880, -23733610, 574782136, -6066574082, 23063767496, 1306804904,
    19195078240, 99691196928, 5798373293056, 140546260769280, -1838864889858048,
)


def closed_form(n, coefficient=154924827300000):
    return (
        Fraction(coefficient * n + 5704752193340625, 31250000000) * 20**n
        - Fraction(3073238635, 354294) * 18**n
        - Fraction(13406475, 235298) * 14**n
        - Fraction(105, 8192) * 8**n
    )


def main(path):
    terms = {}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            n, value = map(int, line.split())
            terms[n] = value
    assert set(terms) == set(range(764))
    denominator = [1]
    for root in (8, 14, 18, 20, 20):
        denominator = [
            a - root * b for a, b in zip(denominator + [0], [0] + denominator)
        ]
    for n, value in terms.items():
        if n > 5:
            assert value == closed_form(n), n
        expected = NUMERATOR[n] if n < len(NUMERATOR) else 0
        assert sum(q * terms.get(n - j, 0) for j, q in enumerate(denominator)) == expected, n
    assert closed_form(6, 1549248273000000) == Fraction(152125176755328, 5)
    print("Matched all 764 generating-function coefficients and all 758 closed-form terms.")


if __name__ == "__main__":
    main(sys.argv[1])
