"""Check the archived edge table and the recurrence in the Lean statement."""

from pathlib import Path
import re
import sys

from check import closed_form, net


def integer_table(source, name, arity):
    contents = source.split(f"def {name} ", 1)[1].split(":= [", 1)[1].split("]", 1)[0]
    columns = rf"-?\d+(?:, -?\d+){{{arity-1}}}"
    return [tuple(map(int, row.split(", "))) for row in re.findall(rf"\(({columns})\)", contents)]


def main(archive):
    source = Path(__file__).with_name("Statement.lean").read_text()
    graph = net(archive)
    edges = integer_table(source, "edges", 5)
    actual = {(u, v, x, y, z) for u, neighbors in graph.items() for v, x, y, z in neighbors}
    assert len(edges) == 144
    assert actual == set(edges) | {(v, u, -x, -y, -z) for u, v, x, y, z in edges}

    coefficients = integer_table(source, "recurrenceCoefficients", 3)
    assert len(coefficients) == 20
    # On each positive residue class the recurrence applied to the
    # closed form is a polynomial of degree at most five.
    maximum = 6 * 504
    values = [closed_form(n) for n in range(maximum + len(coefficients))]
    for n in range(maximum + 1):
        assert sum(
            (c3*n**3 + c2*n*n + c1*n)*values[n+j]
            for j, (c3, c2, c1) in enumerate(coefficients)
        ) == 0, n
    print("All 144 edges and all recurrence residue classes match.")


if __name__ == "__main__":
    main(sys.argv[1])
