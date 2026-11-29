"""Write the single-file Left to Solve proof to standard output."""

from pathlib import Path


SOURCES = (
    "Compression", "LayoutSearch", "RankLayout", "LayoutSound", "Stretch",
    "LayoutSymmetry", "ShapeSets", "ShapeFormulas", "CanonicalSplit",
    "CanonicalTwoFull", "CanonicalStrips", "PartitionGaps", "CanonicalColumns",
    "FamilyCount", "GapSeries", "FamilySeries", "WeightedSeries",
    "GeneratingFunction", "OrdinaryRecurrence", "FloorFormula", "FloorLimit",
)

MERGED_NAMESPACE = "OMA.S_oeis_a387171"
MODEL_NAMESPACE = "A387171Model"


def main():
    root = Path(__file__).resolve().parent
    sources = [(root / f"{name}.lean").read_text().splitlines() for name in SOURCES]
    imports = sorted(
        {line for source in sources for line in source if line.startswith("import Mathlib.")}
    )
    print("import OMAStatements.S_oeis_a387171", *imports, sep="\n")
    print("\n")
    statement = (root / "Statement.lean").read_text()
    model = statement[statement.index(f"namespace {MERGED_NAMESPACE}"):
                      statement.index("\ntheorem main")]
    print(model.replace(MERGED_NAMESPACE, MODEL_NAMESPACE))
    print(f"end {MODEL_NAMESPACE}")
    print()
    for source in sources:
        body = "\n".join(
            line for line in source if not line.startswith(("import ", "#print axioms"))
        )
        print(body.replace(MERGED_NAMESPACE, MODEL_NAMESPACE))
    print()
    print((root / "MergedStatement.lean").read_text())


if __name__ == "__main__":
    main()
