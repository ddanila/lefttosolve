"""Write the single-file Left to Solve proof to standard output."""

from pathlib import Path


SOURCES = (
    "Compression", "LayoutSearch", "RankLayout", "LayoutSound", "Stretch",
    "LayoutSymmetry", "ShapeSets", "ShapeFormulas", "CanonicalSplit",
    "CanonicalTwoFull", "CanonicalStrips", "PartitionGaps", "CanonicalColumns",
    "FamilyCount", "GapSeries", "FamilySeries", "WeightedSeries",
    "GeneratingFunction", "OrdinaryRecurrence", "FloorFormula", "FloorLimit",
)

SOLUTION = """theorem OMA.solution : type_of% @OMA.S_oeis_a387171.main :=
  ⟨A387171.generating_function, A387171.ordinary_recurrence, A387171.sparse_recurrence,
    A387171.floor_formula, A387171.leading_asymptotic_of_floor A387171.floor_formula⟩
"""


def main():
    root = Path(__file__).resolve().parent
    sources = [(root / f"{name}.lean").read_text().splitlines() for name in SOURCES]
    imports = sorted(
        {line for source in sources for line in source if line.startswith("import Mathlib.")}
    )
    print("import OMAStatements.S_oeis_a387171", *imports, sep="\n")
    for source in sources:
        print("\n".join(line for line in source if not line.startswith(("import ", "#print axioms"))))
    print(SOLUTION)


if __name__ == "__main__":
    main()
