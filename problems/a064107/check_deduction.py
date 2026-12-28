"""Reproduce the continued-fraction part of @xiaopengu114-lang's proof.

Use the separately checked real transcendence statement as a hypothesis.
Emit a Lean audit file on stdout. Both inputs are pinned by Git blob ID.
"""

import hashlib
import sys
from pathlib import Path


def read(path, expected):
    data = Path(path).read_bytes()
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != expected:
        raise ValueError(f"unexpected file revision for {path}")
    return data.decode().replace("\r\n", "\n")


def generate(source, statement):
    ext = read(source, "a5c33d1acb285cbed455b0eed7bd518219242088")
    site = read(statement, "bded7eae80c0d09ca76c0ca6fc0a8f13fe2ad64f")
    # Retain exactly the site's two definitions and the goal it asks about.
    ns = "OMA.S_oeis_a064107"
    prefix, claim = site.split("theorem main :")
    goal = claim.split(":= by", 1)[0].strip()
    definitions = prefix[prefix.index("namespace " + ns):].strip()
    if definitions not in ext:
        raise ValueError("the two definitions differ")
    local_claim, tail = ext.split("theorem solution_of_expOverLog (h : ExpOverLog) :")
    goal2, body = tail.split(":= by\n  have hx := tower_of_expOverLog h\n")
    if goal2.strip() != goal:
        raise ValueError("the two continued-fraction goals differ")
    # Keep the original attribution. Use only mathlib in this replay.
    intro, imports = local_claim.split("import ExpInput\n")
    print(intro + imports.split("namespace " + ns)[0].strip())
    print("import Mathlib.FieldTheory.AlgebraicClosure")
    print(prefix + "end " + ns)
    print("noncomputable section\nnamespace A064107\nopen " + ns)
    print("open GenContFract Polynomial")
    print(local_claim[local_claim.index("def tail (x : ℝ)"):])
    print("theorem from_transcendence (hx : Transcendental ℚ (Real.exp (Real.exp 1))) :")
    print("    " + goal + " := by\n" + body)
    print("#print axioms A064107.from_transcendence")
    print("#check A064107.from_transcendence")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_deduction.py A064107.lean oeis-a064107.lean")
    generate(*sys.argv[1:])
