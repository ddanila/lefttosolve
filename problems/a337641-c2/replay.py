"""Join the two pinned source files into a local Lean check for A337641-c2."""

from hashlib import sha256
from pathlib import Path
import sys


def checked(path, expected):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{path} differs from the verified source")
    return data


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: replay.py Solution.lean oeis-a337641-c2.lean > Replay.lean")
    proof = checked(sys.argv[1], "2141f7f68ce228f77977bb479703ae25e9162cff8ee9570794ebf161843b90dd")
    statement = checked(sys.argv[2], "10ade35300af4751c43301832d13911997070d70852a77995f822dcf26c43483").decode()
    original = proof.decode()
    old = "OMA.S_oeis_a337641"
    new = old + "_c2"
    definitions = statement[statement.index("abbrev Point"):statement.index("theorem main")].strip()
    if definitions != original[original.index("abbrev Point"):original.index("end " + old)].strip():
        raise ValueError("the geometry definitions differ")
    goal = statement.split("theorem main : ")[1].split(" := by")[0]
    if goal != original.split(f"theorem {old}.main :\n    (")[1].split(") ∧")[0]:
        raise ValueError("the first conclusion differs")
    extra = statement[statement.index("namespace " + new):]
    if extra.count("  sorry") != 1:
        raise ValueError("expected one open goal in the new statement")
    extra = extra.replace("  sorry", f"  exact {old}.main.1")
    out = proof + f"\n{extra}\n#print axioms {old}.main\n#print axioms {new}.main\n".encode()
    if sha256(out).hexdigest() != "0b24865846ff327e3d81482a6936cdfbb8b4f437cd8e702b747239a45f7bc9a0":
        raise ValueError("unexpected combined file")
    sys.stdout.buffer.write(out)


if __name__ == "__main__":
    main()
