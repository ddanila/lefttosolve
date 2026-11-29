"""Write the single-file OMA proof to standard output."""

from pathlib import Path


SOURCES = ("Moments", "Binomial", "Fraction", "Entringer", "Trigonometric", "Submission")
STATEMENT_IMPORT = "import OMAStatements.S_oeis_a125054"


def main():
    root = Path(__file__).resolve().parent
    sources = [(root / f"{name}.lean").read_text().splitlines() for name in SOURCES]
    imports = sorted(
        {line for source in sources for line in source if line.startswith("import Mathlib.")}
    )
    print(STATEMENT_IMPORT, *imports, sep="\n")
    for source in sources:
        print("\n".join(line for line in source if not line.startswith(("import ", "#print axioms"))))


if __name__ == "__main__":
    main()
