"""Verify the twenty lattice-disk minima or emit their Lean proof with --lean."""

import argparse
from math import isqrt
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


SCALE = 1 << 16
NEAR = SCALE // 128
NEAR_POLYGONS = (
    ((0, 0), (0, NEAR), (NEAR // 4, NEAR)),
    ((0, 0), (NEAR // 4, NEAR), (NEAR, NEAR)),
)


def cell_vertices(x, y, width):
    vertices = [(x, y), (x, y + width), (x + width, y + width)]
    if x < y:
        vertices.append((x + width, y))
    return vertices


def intervals(diameter, vertices):
    radius = diameter * SCALE // 2
    half = diameter // 2
    for x in range(-half, half + 2):
        lo, hi = -half, half + 1
        for u, v in vertices:
            remainder = radius**2 - (x * SCALE - u)**2
            if remainder < 0:
                lo, hi = 1, 0
                break
            reach = isqrt(remainder)
            lo = max(lo, -((reach - v) // SCALE))
            hi = min(hi, (reach + v) // SCALE)
        yield (lo, hi) if lo <= hi else (1, 0)


def lean_rows(rows):
    return "#[" + ", ".join(f"({lo},{hi})" for lo, hi in rows) + "]"


def lower_bound(diameter, target, points):
    near_certified = all(
        covered_at_vertices(diameter, points, SCALE, vertices) >= target
        for vertices in NEAR_POLYGONS
    )
    checked = 0

    def visit(x, y, width):
        nonlocal checked
        if x > y or (near_certified and y + width <= NEAR):
            return (x, y, width, ())
        checked += 1
        vertices = cell_vertices(x, y, width)
        if covered_at_vertices(diameter, points, SCALE, vertices) >= target:
            return (x, y, width, ())
        assert width > 1, (diameter, x, y)
        half = width // 2
        children = tuple(visit(x + dx, y + dy, half)
                         for dx, dy in ((0, 0), (half, 0), (0, half), (half, half)))
        return (x, y, width, children)

    return visit(0, 0, SCALE // 2), checked, near_certified


def uses_near(tree):
    x, y, width, children = tree
    if children:
        return any(uses_near(child) for child in children)
    return x <= y and y + width <= NEAR


def emit_tree(diameter, target, tree, near_certified):
    x, y, width, children = tree
    depth = width.bit_length() - 1
    name = f"cell{diameter}_{depth}_{x}_{y}"
    child_names = [emit_tree(diameter, target, child, near_certified) for child in children]
    if not children and x <= y and not (near_certified and y + width <= NEAR):
        print("set_option maxRecDepth 8192 in")
    print(f"private theorem {name} : CellBound {diameter} {target} {depth} {x} {y} :=")
    if child_names:
        print("  join_children " + " ".join(child_names))
    elif x > y:
        print("  outside_leaf (by decide)")
    elif near_certified and y + width <= NEAR:
        print(f"  near{diameter} (by decide)")
    else:
        rows = list(intervals(diameter, cell_vertices(x, y, width)))
        assert sum(max(hi + 1 - lo, 0) for lo, hi in rows) >= target
        print(f"  ordinary_leaf {lean_rows(rows)} (by decide +kernel)")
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
        tree, cells, near_certified = lower_bound(diameter, target, points)
        if options.lean:
            if near_certified and uses_near(tree):
                left, right = (lean_rows(intervals(diameter, v)) for v in NEAR_POLYGONS)
                print("set_option maxRecDepth 8192 in")
                print(f"private theorem near{diameter} {{k x y : ℕ}} (h : y+2^k ≤ {NEAR}) :")
                print(f"    CellBound {diameter} {target} k x y :=")
                print(f"  near_leaf {left} {right} h (by decide +kernel) (by decide +kernel)\n")
            roots.append(emit_tree(diameter, target, tree, near_certified))
        else:
            print(f"{diameter}: exact minimum {target}, {cells} subdivision cells checked")
    if options.lean:
        print("private theorem lowerCases (n : ℕ) (u : ℤ × ℤ) (target : ℕ)")
        print("    (h : (n,u,target) ∈ upperCases) : CellBound n target 15 0 0 := by")
        print("  simp only [upperCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h")
        print("  rcases h with " + " | ".join(["h"] * len(roots)))
        print("  all_goals rcases h with ⟨rfl, _, rfl⟩")
        for root in roots:
            print(f"  · exact {root}")
        print("""
end A123689

open A123689 OMA.S_oeis_a123689 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123689.main := by
  calc
    _ = upperCases.map (fun d => a d.1) := rfl
    _ = upperCases.map (fun d => d.2.2) := by
      apply List.map_congr_left
      rintro ⟨n,u,target⟩ h
      exact minimum_of_checked n target (lowerCases n u target h)
        ⟨rationalCenter 1000 u, upper_witness n u target h⟩
    _ = _ := rfl
""")


if __name__ == "__main__":
    main()
