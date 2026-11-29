"""Check the A299898 conjectures against OEIS and the archived periodic net."""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sys


NUMERATOR = [1, 3, 5, 7, 11, 17, 22, 27, 32, 35, 36, 36, 35, 32, 27, 22, 18, 13, 8, 5, 3, 1]


def closed_form(n):
    mod7 = ((3*n*n+3*n+1) % 7 + n % 7 + (n+1) % 7 - (n+2) % 7 - (n+4) % 7)
    mod8 = 4*((n+5) % 8) + 3*((n+4) % 8) - 4*((n+7) % 8) - 3*(n % 8)
    mod9 = (
        (7*n+4) % 9 + 2*(n % 9) + (n+1) % 9 + (n+2) % 9
        - (n+3) % 9 - 2*((n+4) % 9) - 2*((n+5) % 9) + (n+8) % 9
    )
    return (
        Fraction(11, 7)*n*n - Fraction(13, 63)*n + Fraction(31, 42)
        + Fraction(mod7, 7) + (n*n+n+2) % 4 + Fraction(mod8, 8)
        + Fraction(mod9, 9) - (n == 0)
    )


def denominator():
    coefficients = [1]
    for factor in ([1, -1],) * 3 + ([1, 1, 1], [1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1]*7):
        product = [0] * (len(coefficients) + len(factor) - 1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(factor):
                product[i+j] += a*b
        coefficients = product
    return coefficients


def net(path):
    for record in Path(path).read_text().split("\nend"):
        fields = dict(line.split(maxsplit=1) for line in record.splitlines() if len(line.split()) > 1)
        if fields.get("id") == "ftu":
            dimension, *key = map(int, fields["key"].split())
            assert dimension == 3 and len(key) % 5 == 0
            neighbors = defaultdict(list)
            for i in range(0, len(key), 5):
                u, v, x, y, z = key[i:i+5]
                neighbors[u].append((v, x, y, z))
                neighbors[v].append((u, -x, -y, -z))
            return neighbors
    raise ValueError("ftu record missing")


def shells(neighbors, seed, radius):
    frontier = {(seed, 0, 0, 0)}
    visited = frontier.copy()
    yield 1
    for _ in range(radius):
        adjacent = {
            (v, x+dx, y+dy, z+dz)
            for u, x, y, z in frontier
            for v, dx, dy, dz in neighbors[u]
        }
        frontier = adjacent - visited
        visited.update(frontier)
        yield len(frontier)


def main(bfile, archive):
    terms = {
        int(n): int(value)
        for line in Path(bfile).read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
        for n, value in [line.split()]
    }
    assert set(terms) == set(range(128))
    q = denominator()
    assert all(sum(qj * j**degree for j, qj in enumerate(q)) == 0 for degree in range(3))
    assert all(value == closed_form(n) for n, value in terms.items())
    for n in range(len(q) + 504):
        coefficient = sum(qj * closed_form(n-j) for j, qj in enumerate(q) if n >= j)
        expected = NUMERATOR[n] if n < len(NUMERATOR) else 0
        assert coefficient == expected, n

    neighbors = net(archive)
    prefix = list(terms[n] for n in range(11))
    seeds = [u for u in sorted(neighbors) if list(shells(neighbors, u, 10)) == prefix]
    assert seeds
    for n, count in enumerate(shells(neighbors, seeds[0], 127)):
        assert count == terms[n], (n, count, terms[n])
    print(f"ftu has {len(neighbors)} quotient vertices. Seed {seeds[0]} matches all 128 terms.")
    print(f"Seeds matching through radius 10: {seeds}")
    print("Both published formulas agree with all terms and the 504-period coefficient check.")


if __name__ == "__main__":
    main(*sys.argv[1:])
