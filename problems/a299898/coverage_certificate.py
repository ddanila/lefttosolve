"""Construct exact cone-coverage witnesses from the ftu facet normals."""

from fractions import Fraction
import sys

from check import net
from polytope import cross, difference, dot, facet_triangles, growth_polytope
from verify_distances import dual_basis


ZERO = (0, 0, 0)


def negate(vector):
    return tuple(-x for x in vector)


def witness(dual, normals, normal, divider):
    candidates = [(None, divider)]
    candidates.extend((other, difference(normal, other)) for other in normals if other != normal)
    for other, row in candidates:
        if cross(dual, row) != ZERO or dot(dual, row) <= 0:
            continue
        k = next(i for i, value in enumerate(row) if value)
        ratio = Fraction(dual[k], row[k])
        assert ratio > 0
        assert tuple(ratio.denominator*x for x in dual) == tuple(ratio.numerator*x for x in row)
        return other, ratio.denominator, ratio.numerator
    raise ValueError(f"no positive proportionality for dual row {dual}")


def certificate(graph):
    scale, points, planes = growth_polytope(graph)
    normals = [normal for normal, bound in planes if bound == scale]
    assert len(normals) == len(planes)
    cone_index = 0
    regions = []
    for normal, bound in planes:
        faces = facet_triangles(points, normal, bound)
        divider = ZERO
        if len(faces) == 2:
            diagonal = sorted(set(faces[0]) & set(faces[1]))
            divider = cross(*diagonal)
            first = next(iter(set(faces[0]) - set(faces[1])))
            if dot(divider, first) < 0:
                divider = negate(divider)
            assert dot(divider, first) > 0
        branches = []
        for i, face in enumerate(faces):
            signed_divider = divider if i == 0 else negate(divider)
            dual = dual_basis(tuple(points[p][2] for p in face))
            branches.append((cone_index, tuple(witness(row, normals, normal, signed_divider)
                                               for row in dual)))
            cone_index += 1
        regions.append((normal, divider, branches))
    assert cone_index == 98
    return regions


def lean_table(regions):
    indices = {normal: i for i, (normal, _, _) in enumerate(regions)}

    def vector(values):
        return "⟨" + ", ".join(map(str, values)) + "⟩"

    def branch(data):
        index, rows = data
        witnesses = []
        for other, p, q in rows:
            reference = "none" if other is None else f"(some {indices[other]})"
            witnesses.append(f"⟨{reference}, {p}, {q}⟩")
        return f"⟨{index}, ![" + ", ".join(witnesses) + "]⟩"

    for i, (normal, divider, branches) in enumerate(regions):
        comma = "," if i+1 < len(regions) else ""
        print(f"  ⟨{vector(normal)}, {vector(divider)},")
        print(f"    {branch(branches[0])},")
        print(f"    {branch(branches[-1])}⟩{comma}")


def main(archive, mode=None):
    regions = certificate(net(archive))
    if mode == "--lean":
        lean_table(regions)
        return
    checks = sum(len(rows) for _, _, branches in regions for _, rows in branches)
    internal = sum(other is None for _, _, branches in regions for _, rows in branches
                   for other, _, _ in rows)
    print(f"Certified {checks} dual rows over {len(regions)} maximizing-normal regions.")
    print(f"Exactly {internal} dual rows use a quadrilateral's diagonal.")


if __name__ == "__main__":
    main(*sys.argv[1:])
