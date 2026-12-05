"""Verify the twenty lattice-disk minima or emit their Lean proof with --lean."""

import argparse
from pathlib import Path

CASES = (
    (332, 489, 496), (374, 0, 1), (408, 225, 500), (438, 0, 1),
    (484, 248, 498), (522, 0, 1), (560, 491, 497), (608, 0, 125),
    (648, 492, 492), (698, 0, 484), (740, 492, 499), (794, 0, 1),
    (846, 125, 500), (894, 0, 1), (952, 493, 495), (1006, 0, 1),
    (1060, 494, 497), (1124, 0, 83), (1184, 443, 495), (1248, 0, 365),
)


def window(diameter):
    half = diameter // 2
    return [(x, y) for x in range(-half, half + 2) for y in range(-half, half + 2)]


def covered_at_vertices(diameter, points, denominator, vertices):
    radius = diameter * denominator // 2
    assert 2 * radius == diameter * denominator
    return sum(
        all((x * denominator - u) ** 2 + (y * denominator - v) ** 2 <= radius ** 2
            for u, v in vertices)
        for x, y in points
    )


def lower_bound(diameter, target, points):
    denominator = 1 << 16
    near = denominator // 128
    corner = near // 4
    near_polygons = (
        ((0, 0), (0, near), (corner, near)),
        ((0, 0), (corner, near), (near, near)),
    )
    near_certified = all(
        covered_at_vertices(diameter, points, denominator, vertices) >= target
        for vertices in near_polygons
    )
    checked = 0

    def visit(x, y, width):
        nonlocal checked
        if x > y or (near_certified and y + width <= near):
            return (x, y, width, ())
        checked += 1
        right, top = x + width, y + width
        vertices = [(x, y), (x, top), (right, top)]
        if x < y:
            vertices.append((right, y))
        if covered_at_vertices(diameter, points, denominator, vertices) >= target:
            return (x, y, width, ())
        assert width > 1, (diameter, x, y)
        half = width // 2
        children = tuple(visit(x + dx, y + dy, half)
                         for dx, dy in ((0, 0), (half, 0), (0, half), (half, half)))
        return (x, y, width, children)

    return visit(0, 0, denominator // 2), checked


def emit_tree(diameter, target, tree):
    x, y, width, children = tree
    depth = width.bit_length() - 1
    name = f"cell{diameter}_{depth}_{x}_{y}"
    child_names = [emit_tree(diameter, target, child) for child in children]
    if not child_names:
        print("set_option maxRecDepth 8192 in")
    print(f"private theorem {name} :")
    print(f"    certify {diameter} {target} (nearGood {diameter} {target}) {depth} {x} {y} = true :=")
    if child_names:
        print("  accept_children " + " ".join(child_names))
    else:
        print("  accept_leaf (by decide +kernel)")
    print()
    return name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="emit the single-file platform proof")
    options = parser.parse_args()
    roots = []
    if options.lean:
        geometry = Path(__file__).with_name("Geometry.lean").read_text()
        print(geometry.replace("import Mathlib", "import OMAStatements.S_oeis_a123689", 1))
        print("namespace A123689\n")
    for diameter, (target, x, y) in enumerate(CASES, 21):
        points = window(diameter)
        assert 0 <= x <= y <= 500
        assert covered_at_vertices(diameter, points, 1000, [(x, y)]) == target
        tree, cells = lower_bound(diameter, target, points)
        if options.lean:
            roots.append(emit_tree(diameter, target, tree))
        else:
            print(f"{diameter}: exact minimum {target}, {cells} subdivision cells checked")
    if options.lean:
        print("private theorem lowerCases_checked :")
        print("    upperCases.all (fun (n, _, target) =>")
        print("      certify n target (nearGood n target) 15 0 0) = true := by")
        print("  simp [upperCases,")
        for i in range(0, len(roots), 5):
            print("    " + ", ".join(roots[i:i+5]) + ("," if i+5 < len(roots) else "]"))
        print("""
end A123689

open A123689 OMA.S_oeis_a123689 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123689.main := by
  calc
    _ = upperCases.map (fun d => a d.1) := rfl
    _ = upperCases.map (fun d => d.2.2) := by
      apply List.map_congr_left
      rintro ⟨n,u,target⟩ h
      exact minimum_of_checked n target (List.all_eq_true.mp lowerCases_checked _ h)
        ⟨rationalCenter 1000 u, upper_witness n u target h⟩
    _ = _ := rfl
""")


if __name__ == "__main__":
    main()
