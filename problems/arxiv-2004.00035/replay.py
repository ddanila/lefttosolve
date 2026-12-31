"""Generate a Lean 4.37.1 disproof of the exact McCarty statement."""
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REV = "3f7ce8419cacb142b19f620917fa1b3c0f61378e"
MOD = "OMAReductions.R_arxiv_2004_00035_R1"
TARGET = "OMA.S_arxiv_2004_00035.main"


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


def main(statement, reduction, project):
    step = check(reduction, "60ffbcd1975f7a8bc967be13634535e85b3985b9", git=True)
    tail = "def H2 : Prop :=" + once(step, "def H2 : Prop :=")[1].split("\n\n")[0]
    raw = check(statement, "4b48ec54fa0163ca287eeab329aa287a11d6677e", git=True)
    target = once(once(raw, "theorem main :")[1], " := by")[0]
    average = "noncomputable def avgDegree" + once(
        raw, "noncomputable def avgDegree")[1].split("\n\n")[0]
    src = (HERE / "Implication.lean").read_text(encoding="utf-8")
    if REV not in src:
        raise ValueError("Check the revision of the solution")
    hypothesis = once(once(src, "def SixCycle : Prop :=")[1],
                      "\n\nprivate def square")[0]
    body = check(project / "Avoidability" / "Cycles.lean",
                 "5c1b1ef420dd86f79bf7847c9db519718ab6edb17900a1e8fcf1a3a69b69e57a")
    if once(body, "theorem six_cycle :")[1].split(" := by", 1)[0] != hypothesis:
        raise ValueError("The type no longer agrees with six_cycle")
    header, code = once(src, "import " + MOD)
    before, after = once(code, "theorem transfer")
    left, right = once(after, "(type_of% @" + TARGET + ")")
    print(header + "import Avoidability.Cycles\n"
          "import Mathlib.Combinatorics.SimpleGraph.Girth\n"
          "import Mathlib.Combinatorics.SimpleGraph.DegreeSum")
    print("\nnamespace OMA.S_arxiv_2004_00035\n")
    print(average + "\n\nend OMA.S_arxiv_2004_00035")
    print("\nnamespace OMA.R_arxiv_2004_00035_R1\nopen OMA.S_arxiv_2004_00035")
    print(tail + "\n\nend OMA.R_arxiv_2004_00035_R1")
    print(before + "def Question : Prop :=" + target + "\n")
    print("theorem transfer" + left + "Question" + right)
    print("theorem counterexample : ¬ OMA.R_arxiv_2004_00035_R1.H2 :=\n"
          "  McCarty.tail_false Avoidability.Literal.six_cycle")
    print("#print axioms counterexample")
    print("theorem answer : ¬ McCarty.Question :=\n"
          "  McCarty.transfer Avoidability.Literal.six_cycle")
    print("#print axioms Avoidability.Literal.six_cycle")
    print("#print axioms answer")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
