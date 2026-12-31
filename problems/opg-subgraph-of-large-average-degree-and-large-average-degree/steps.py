"""Assemble the girth disproofs against pinned statements, reductions and proofs."""
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASE = "opg-subgraph-of-large-average-degree-and-large-average-degree"
MOD = "R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2"
FILES = [
    ("reductions", ".R2", "fb2d3b1653901b3c91d63ea8851d72c5d9e7020b"),
    ("reductions", ".R2.H2.R2", "611c28698c7ef06a94156c030b8dd8fd72305092"),
    ("reductions", ".R2.H2.R3", "63ac9787e9316cfa9db89539957e7102e9ea74c4"),
    ("proofs", ".R2.H2.R2.H1", "d7a8645d7e1912bda714e3575a7d266e01f9be48"),
    ("proofs", ".R2.H2.R3.H1", "256d295f11d582df12cf554408c26a7d1105b78a"),
]


def read(root, family, suffix, digest):
    p = root / family / (BASE + suffix + ".lean")
    data = p.read_bytes()
    if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != digest:
        raise ValueError(f"Unexpected source version for {p}")
    return data.decode().replace("\r\n", "\n")


def body(source):
    imports, rest = [], []
    for line in source.splitlines():
        if line.startswith("import "):
            imports.append(line)
        else:
            rest.append(line)
    if not imports:
        raise ValueError("Missing import")
    return "\n".join(rest).strip() + "\n"


def main(root, branch):
    rd, r2, r3, p2, p3 = [read(root, *row) for row in FILES]
    if branch not in {"R2", "R3"}:
        raise ValueError("Use R2 or R3")
    child, proof = (r2, p2) if branch == "R2" else (r3, p3)
    print("import Replay\nimport Mathlib.Combinatorics.SimpleGraph.DegreeSum\n"
          "import Mathlib.Combinatorics.SimpleGraph.Matching\n"
          "import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.FieldSimp")
    question = "type_of% @OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main"
    if rd.count(question) != 1:
        raise ValueError("Check the original question")
    print(body(rd).replace(question, "LargeGirth.Question"))
    print(body((HERE / "GirthTail.lean").read_text()))
    print("theorem tail_negation : ¬ OMA." + MOD + ".H2 :=\n"
          "  LargeGirth.tail_false DegreeAvoidability.thomassen_counterexample")
    print("#print axioms tail_negation")
    # Lean 4.37 calls this alternative of Nat.strong_induction_on 'ind'.
    if branch == 'R2':
        label = "    | h g ih =>"
        if child.count(label) != 1:
            raise ValueError("Check the induction syntax")
        child = child.replace(label, "    | ind g ih =>")
    print(body(child))
    print(body(proof))
    print(body((HERE / ("Falsity" + branch + ".lean")).read_text()))
    print("theorem step_negation : ¬ OMA." + MOD + "_H2_" + branch + ".H2 :=\n"
          "  LargeGirth.false_" + branch + " DegreeAvoidability.thomassen_counterexample")
    print("#print axioms step_negation")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
