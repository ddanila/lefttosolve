"""Generate the single-file Left to Solve proof from the RCSR archive."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

import generate_bellman_proof
import generate_cutoff_proof
import generate_face_chunks


SOURCES = (
    "Ball", "Bellman", "ClosedFormPeriod", "Eliminate", "RaySeries", "ConeCutoff",
    "ConeCoordinates", "GroupedCutoff", "DistanceFormula", "ConeOverlap", "Coverage",
    "GlobalDistance", "BaseTable", "OpenFaces", "FiniteBellman", "FaceCoordinates",
    "PackedBellman", "FaceSeries", "HintedRows", "ShellSeries", "CellCoverage",
    "ClearDenominator", "PolynomialLists", "PolynomialCertificate", "ClosedFormSeries",
    "FaceTable", "ClosedFormRecurrence", "FaceChunks",
)

SOLUTION = """open OMA.S_oeis_a299898 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299898.main := by
  have pairs : A299898.PairsChecked := A299898.all_grouped_pairs
  have rational : denominator * generatingFunction = numerator := by
    rw [A299898.generatingFunction_eq_faceSum pairs (A299898.finite_bellman pairs)]
    exact A299898.rational_faceSum pairs
  exact ⟨rational, A299898.closed_form_of_rational rational, A299898.recurrence_of_rational rational⟩
"""


def generated_source(generator, *args):
    stream = StringIO()
    with redirect_stdout(stream):
        generator(*args)
    return stream.getvalue().splitlines()


DECLARATION = re.compile(
    r"(?m)^(?=(?:@\[[^\n]+\] )?(?:(?:private|noncomputable) )?"
    r"(?:theorem|def|abbrev|example|lemma|instance|structure) )"
)


def submission_source(lines):
    # The official lint accepts numeric options on individual declarations.
    # Definitions elaborate synchronously, so large kernel checks run in sequence.
    options = [
        line + " in" for line in lines
        if line.startswith(("set_option maxHeartbeats", "set_option maxRecDepth"))
        and not line.endswith(" in")
    ]
    body = "\n".join(
        line for line in lines
        if not line.startswith(("import ", "#print axioms", "set_option Elab.async"))
        and not (line.startswith("set_option ") and not line.endswith(" in"))
    )
    preamble, *declarations = DECLARATION.split(body)
    parts = [preamble]
    for declaration in declarations:
        if "decide +kernel" in declaration:
            declaration = re.sub(r"^((?:private )?)theorem ", r"\1def ", declaration)
        parts.append("".join(option + "\n" for option in options) + declaration)
    return "".join(parts)


def main(archive):
    root = Path(__file__).resolve().parent
    sources = [(root / f"{name}.lean").read_text().splitlines() for name in SOURCES]
    sources.extend((
        generated_source(generate_cutoff_proof.main, 98),
        generated_source(generate_bellman_proof.main, archive),
        generated_source(generate_face_chunks.main, archive, "--lean"),
    ))
    imports = sorted({
        line for source in sources for line in source if line.startswith("import Mathlib.")
    })
    print("import OMAStatements.S_oeis_a299898", *imports, sep="\n")
    for source in sources:
        print(submission_source(source))
    print(SOLUTION)


if __name__ == "__main__":
    main(sys.argv[1])
