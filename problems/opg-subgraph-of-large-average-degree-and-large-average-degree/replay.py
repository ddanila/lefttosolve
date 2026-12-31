"""Generate a Lean 4.37.1 replay for the exact upstream question and solution."""
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REV = "3f7ce8419cacb142b19f620917fa1b3c0f61378e"
MOD = "OMAStatements.S_opg_subgraph_of_large_average_degree_and_large_average_degree"
TARGET = "OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main"
NAME = "thomassen_counterexample"


def check(path, digest, git=False):
    data = path.read_bytes()
    actual = (hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data)
              if git else hashlib.sha256(data))
    if actual.hexdigest() != digest:
        raise ValueError(f"Unexpected source version for {path}")
    return data.decode()


def once(text, key):
    if text.count(key) != 1:
        raise ValueError(f"Expected a single {key!r}")
    return text.split(key)


def main(statement, project):
    raw = check(statement, "ccb5b0111e12de66a04e3b7e8ff829453a3389a5", git=True)
    target = once(once(raw, "theorem main : ")[1], " := by")[0]
    src = (HERE / "Implication.lean").read_text(encoding="utf-8")
    if REV not in src:
        raise ValueError("Check the revision of the solution")
    hypothesis = once(once(src, "def Counterexample : Prop :=")[1],
                      "\n\ntheorem count_edges")[0]
    for name, digest in [
        ("Solution.lean", "8ec85f466a6dcd7fa4946d69c356d641c8e1a79a89d3def5a4143243949d6e84"),
        ("Challenge.lean", "7329673b7ecc487ce485af60a8168a50317bbd3cb39d5d47125049aa41f66f95"),
    ]:
        body = check(project / name, digest)
        if once(body, "theorem " + NAME + " :")[1].split(" := by", 1)[0] != hypothesis:
            raise ValueError(f"The type no longer agrees with {name}")
    header, code = once(src, "import " + MOD)
    before, after = once(code, "theorem transfer")
    left, right = once(after, "(type_of% @" + TARGET + ")")
    print(header + "import Solution\nimport Mathlib.Basic.Real.Basic\nimport Mathlib.Tactic.NormNum")
    print(before + "def Question : Prop := " + target + "\n")
    print("theorem transfer" + left + "Question" + right)
    print("theorem answer : ¬ LargeGirth.Question :=\n"
          "  LargeGirth.transfer DegreeAvoidability." + NAME)
    print("#print axioms DegreeAvoidability." + NAME)
    print("#print axioms answer")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
