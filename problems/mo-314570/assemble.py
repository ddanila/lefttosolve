"""Print the self-contained platform proof from the modular Lean sources."""

from pathlib import Path

SOURCE = Path(__file__).resolve().parent
MODULES = (
    "Arrow", "DerivedSplit", "Classification", "Product", "TwoBlocks", "Line",
    "TransportShift", "Generator", "Endomorphisms", "Scalars", "Witness",
    "WitnessExt", "Solution",
)


def module_body(name):
    lines = []
    notations = {}
    for line in (SOURCE / f"{name}.lean").read_text().splitlines():
        if line.startswith("import "):
            continue
        if line.startswith('local notation "'):
            key, expression = line[len('local notation "'):].split('" => ', 1)
            notations[key] = f"({expression})"
            continue
        for key, expression in notations.items():
            line = line.replace(key, expression)
        lines.append(line)
    return "\n".join(lines).strip()


if __name__ == "__main__":
    print("\n\n".join(["import OMAStatements.S_mo_314570", *map(module_body, MODULES)]))
