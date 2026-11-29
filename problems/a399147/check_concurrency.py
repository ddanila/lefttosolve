"""Filter the Poonen–Rubinstein classification for midpoint-aligned polygon sides."""
import argparse
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm
from pathlib import Path
import re


# Entries are (constant, coefficient of t), in the order U,V,W,X,Y,Z.
FAMILIES = (
    (((Q(1, 6), 0), (0, 1), (Q(1, 3), -2), (Q(1, 3), 1), (0, 1), (Q(1, 6), -1)), Q(1, 6)),
    (((Q(1, 6), 0), (Q(1, 2), -3), (0, 1), (Q(1, 6), -1), (0, 2), (Q(1, 6), 1)), Q(1, 6)),
    (((Q(1, 6), 0), (Q(1, 6), -2), (0, 2), (Q(1, 6), -2), (0, 1), (Q(1, 2), 1)), Q(1, 12)),
    (((Q(1, 3), -4), (0, 1), (Q(1, 3), 1), (Q(1, 6), -2), (0, 3), (Q(1, 6), 1)), Q(1, 12)),
)


def cyclic_gaps(row):
    first, second = row[:3], row[3:]
    for odd, even in ((first, second), (second, first)):
        for a, b in product(set(permutations(odd)), set(permutations(even))):
            yield tuple(gap for pair in zip(a, b) for gap in pair)


def evaluate(line, parameter):
    intercept, slope = line
    return intercept + slope * parameter


def chord_sizes(gaps):
    return tuple(sum(gaps[i:i + 3]) for i in range(3))


def closed_parameter_bounds(gaps, upper):
    """Intersect the relaxed geometric constraints, including boundary cases."""
    lower = Q(0)
    exterior_a, exterior_b = gaps[-1]
    lengths = tuple(tuple(map(sum, zip(*gaps[i:i + 3]))) for i in range(3))
    inequalities = (*gaps, (exterior_a - Q(5, 12), exterior_b),
                    *((Q(1, 3) - a, -b) for a, b in lengths))
    for a, b in inequalities:
        if b > 0:
            lower = max(lower, Q(-a, b))
        elif b < 0:
            upper = min(upper, Q(-a, b))
        elif a < 0:
            return None
    return (lower, upper, lengths) if lower <= upper else None


def specialize_family(gaps, limit):
    bounds = closed_parameter_bounds(gaps, limit)
    if bounds is None:
        return
    lower, upper, lengths = bounds
    for a, b in lengths:
        minimum = min(evaluate((a, b), lower), evaluate((a, b), upper))
        if b and minimum > 0:
            for n in range(3, int(1 / minimum) + 1):
                parameter = (Q(1, n) - a) / b
                if lower <= parameter <= upper and 0 < parameter < limit:
                    yield tuple(evaluate(line, parameter) for line in gaps)
            return
    raise ValueError("family needs a separate parameter argument")


def polygon_orders(gaps):
    if min(gaps) <= 0 or gaps[-1] <= Q(5, 12):
        return None
    orders = tuple(1 / size for size in chord_sizes(gaps))
    if len(set(orders)) != 3 or any(n < 3 or n.denominator != 1 for n in orders):
        return None
    return tuple(map(int, orders))


def aligned(gaps, orders):
    residues = tuple(Q(1, 2 * n) - sum(gaps[:i]) for i, n in enumerate(orders))
    return all(((residues[i] - residues[j]) * lcm(orders[i], orders[j])).denominator == 1
               for i in range(3) for j in range(i))


def sporadic_rows(text):
    start = text.index("Relation type\n         30")
    end = text.index("Table 4. The 65 sporadic", start)
    rows = []
    for line in text[start:end].splitlines():
        fractions = re.findall(r"\d+/\d+", line)
        if len(fractions) == 6:
            row = tuple(map(Q, fractions))
            if sum(row) != 1 or min(row) <= 0:
                raise ValueError(f"invalid arc lengths {row}")
            rows.append(row)
    if len(rows) != 65 or len(set(rows)) != 65:
        raise ValueError(f"expected 65 distinct sporadic rows, got {len(rows)}")
    return rows


def classify(gap_orders):
    result = set()
    for gaps in gap_orders:
        orders = polygon_orders(gaps)
        if orders is not None:
            result.add((gaps, orders, aligned(gaps, orders)))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper_text", type=Path, help="Poonen–Rubinstein PDF converted with pdftotext -layout")
    args = parser.parse_args()
    families = classify(gaps for row, limit in FAMILIES
                        for order in cyclic_gaps(row) for gaps in specialize_family(order, limit))
    sporadic = classify(gaps for row in sporadic_rows(args.paper_text.read_text())
                        for gaps in cyclic_gaps(row))
    for label, cases in (("families", families), ("sporadic", sporadic)):
        print(label, len(cases))
        for gaps, orders, compatible in sorted(cases):
            print(orders, " ".join(map(str, gaps)), "aligned" if compatible else "incompatible")
        if any(compatible for _, _, compatible in cases):
            raise SystemExit("aligned triple crossing found")
