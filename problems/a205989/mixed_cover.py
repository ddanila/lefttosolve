"""Exact finite checks for the 7^a 23^b covering denominator."""
from fractions import Fraction


def orbit_gaps():
    modulus = 7 * 23
    residues = [1]
    while (r := residues[-1] * 10 % modulus) != 1:
        assert r not in residues
        residues.append(r)
    assert len(residues) == 66
    for p in (7, 23):
        assert pow(10, 66, p * p) != 1
    residues.sort()
    gaps = [b - a for a, b in zip(residues, residues[1:] + [modulus + 1])]
    assert max(gaps) == 8


def scale_gaps():
    # A full multiplicative period, including the final wrap.
    assert 7 * 23**50 < 8 * 10**101
    values = []
    scale = 1
    for b in range(1, 51):
        while scale * 7 <= 23**b:
            scale *= 7
        values.append(Fraction(23**b, scale))
    values.sort()
    assert 1 <= values[0] and values[-1] < 7
    gaps = [b / a for a, b in zip(values, values[1:] + [7 * values[0]])]
    assert max(gaps) < Fraction(11, 10)
    print("Maximum consecutive ratio:", max(gaps))


if __name__ == "__main__":
    orbit_gaps()
    scale_gaps()
