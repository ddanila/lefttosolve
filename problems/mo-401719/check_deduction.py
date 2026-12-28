"""Replay the two Lagarias-ratio deductions with the published exponential theorem as input."""

import hashlib
import sys
from pathlib import Path


def read(path, oid):
    data = path.read_bytes()
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != oid:
        raise ValueError(f"unexpected file revision for {path}")
    return data.decode().replace("\r\n", "\n")


def generate(src, oma):
    interface = read(src / "ExpInput.lean", "f21860129fd21c77c54f4b6d76a540e2f4d01043")
    proof = read(src / "MO401719.lean", "cab3e1ce8b9c3c61bc5f5a218c9189275be64f7d")
    statement = read(oma / "statements/mo-401719.lean", "349be5e30fa3382f0f6bad39625300cef4c97165")
    split = read(oma / "reductions/mo-401719.R2.lean", "46fddb7a32a7f63110b9504fe260f47f3e024e6f")

    defn = statement.split("noncomputable def L ", 1)[1].split("/--", 1)[0].strip()
    if "noncomputable def L " + defn not in proof:
        raise ValueError("Lagarias ratio mismatch")
    target = statement.split("theorem main :")[1].split(":= by", 1)[0].strip()
    step = split.split("def H2 : Prop :=")[1].split("/--", 1)[0].strip()

    # Keep the two original headers and inline only the three definitions
    # from ExpInput. No external binaries or export-manipulation code.
    head, rest = proof.split("import ExpInput\n")
    imports, body = rest.split("namespace OMA.S_mo_401719")
    print(head + imports + interface)
    print("namespace OMA.S_mo_401719" + body)
    print("open OMA.S_mo_401719 OAI.NumberTheory.Transcendence.Exponential")
    for label, prop in [("injective", target), ("step", step)]:
        print(f"theorem verify_{label} (h : ExpOverLog) : {prop} :=")
        print(f"  MO401719.{label}_of_expOverLog h")
        print(f"#print axioms verify_{label}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_deduction.py MO401719_DIR OMA_DIR")
    generate(*map(Path, sys.argv[1:]))
