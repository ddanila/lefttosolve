"""Assemble the compact coverage proof and certificate as one Lean file."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

from export_lean_tables import decode, emit


SOURCE = Path(__file__).resolve().parent
MODULES = (
    "DiagramPreimage", "ResetCriterion", "LocalDigits", "PackedPrefix",
    "CertificateReset", "StreamReset", "DecimalPumping", "PackedPumping",
    "TermTail", "AdmissibleTail", "GreedyRecurrence", "PackedCoverage",
)
IMPORTS = (
    "Mathlib.Data.Nat.Dist", "Mathlib.Data.Nat.Digits.Lemmas",
    "Mathlib.Data.Set.Finite.Lattice", "Mathlib.Tactic.ByContra",
    "Mathlib.Tactic.Convert", "Mathlib.Tactic.IntervalCases", "Std",
)

# Remove independent experiments and the original, uncompacted checker.
EXCLUDED = {
    'DiagramPreimage': [
        ('/-- Characterize a preimage computed', 'def digitWidth'),
        ('def digitClosureCheck', 'def zeroFields'),
        ('def pullMemoSpec', 'def restrictedPullMemoSpec'),
        ('theorem intern_pull_memo_sound', 'theorem intern_restrictedPull_memo_sound'),
        ('def pullChild (', 'def restrictedPullMeaning'),
        ('theorem pull_sound', 'theorem TablesGrow.pullMeaning'),
        ('theorem preList_sound', 'def seedRow'),
        ('/-- The universe reference', 'theorem seedMeaning_reset'),
        ('def verifyStart ', '/-- Zero output from a difference'),
        ('theorem intersection_zero_imp', 'theorem reset_member_of_empty_difference'),
        ('theorem closure_of_empty_escape', 'def predecessorMeaning'),
        ('/-- Test closure directly', 'def resetStepMeaning'),
        ('theorem resetStep_sound', 'theorem resetStepMeaning_iff'),
        ('def levels (', 'theorem levelMeaning_congr'),
        ('attribute [local irreducible] verifyStart levels', '/-- Verify child bounds'),
        ('def checkTables (', 'def checkTablesRestricted'),
        ('def check (bytes', 'end Replay'),
    ],
    'CertificateReset': [
        ('theorem reset_of_check', '/-- Execute a word'),
        ('theorem reset_word_of_check', '/-- The reset property'),
        ('theorem reset_words_of_tables', 'end CertificateReset'),
    ],
    'PackedCoverage': [
        ('theorem coverage_of_check', 'theorem corrected_main_of_reset_words'),
        ('theorem corrected_main_of_tables', 'theorem corrected_main_of_restricted_tables'),
    ],
}

def assemble(certificate, *, packed=False):
    parts = ["\n".join(f"import {name}" for name in IMPORTS), "open scoped BigOperators"]
    for name in MODULES:
        text = (SOURCE / f"{name}.lean").read_text()
        for start, end in EXCLUDED.get(name, []):
            first = text.index(start)
            last = text.index(end, first)
            text = text[:first] + text[last:]
        if name == "DiagramPreimage":
            text = text.replace(
                "theorem TablesGrow.pullMeaning",
                "attribute [local irreducible] apply\n\ntheorem TablesGrow.pullMeaning", 1,
            )
            text = text.replace(
                "def resetStepMeaning",
                "attribute [local irreducible] seed\n\ndef resetStepMeaning", 1,
            )
        parts.append(strip_imports(text))

    exported = StringIO()
    with redirect_stdout(exported):
        emit(*decode(certificate.read_bytes()), packed=packed)
    parts.append(strip_imports(exported.getvalue()))
    return "\n\n".join(parts) + "\n"


def strip_imports(text):
    return "\n".join(
        line for line in text.splitlines()
        if not line.startswith(("import ", 'local notation "ℕ"'))
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--packed", action="store_true")
    args = parser.parse_args()
    print(assemble(args.certificate, packed=args.packed), end="")
