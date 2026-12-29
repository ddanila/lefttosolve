"""Assemble the local EPPA replay from three fixed, externally supplied sources."""
import argparse
from hashlib import sha256
from pathlib import Path


def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{path} differs from the reviewed source")
    return data.decode("utf8")


def replay(author, statement):
    text = checked(statement, "379dd43f11856ba504432040b42bbde933a5e436846b9874ef0058614533155b")
    prefix, claim = text.split("theorem main :")
    target, _ = claim.split(":= by", 1)
    definitions = checked(
        author / "Definitions/Def_TournamentEPPA_Basics.lean",
        "5e267ba043f6c5d995d152d4840f5271f387d825b58ec077c090f68a93b111af",
    )
    proof = checked(
        author / "EPPATournaments/Solution.lean",
        "19213d0acdba8c790941c668681215c74c0ead212f793a75b7d8ba4129adfe70",
    )
    sources = [prefix + "\nend OMA.S_eppa_finite_tournaments\n", definitions, proof]
    imports = sorted({line for s in sources for line in s.splitlines()
                      if line.startswith("import Mathlib.")})
    pieces = ["\n".join(imports)]
    for src in sources:
        pieces.append("\n".join(line for line in src.splitlines()
                                if not line.startswith("import ")).strip())
    transfer = Path(__file__).with_name("Transfer.lean.in").read_text(encoding="utf8")
    if transfer.count("-- TARGET") != 1:
        raise ValueError("expected one target marker")
    pieces.append(transfer.replace("-- TARGET", target.strip() + " := by").rstrip())
    return ("\n\n".join(pieces) + "\n").encode("utf8")


def specialize(data, parent):
    text = checked(parent, "791bff5a21a6914ac243eb8868658879d82acec2ebec9f25d27427005864a795")
    h2 = text[text.index("def H2 : Prop :="):].split("\n\n")[0]
    suffix = f"""
namespace WangTransfer
open OMA.S_eppa_finite_tournaments

{h2}

theorem fromFour : H2 := fun n _ => finiteTournaments n

end WangTransfer
#print axioms WangTransfer.fromFour
"""
    result = data + suffix.encode("utf8")
    if sha256(result).hexdigest() != "0ffb5282ac7f21b70b4fca8d68894806846b0b2f354cbf362829966a2e2f7d85":
        raise ValueError("the H2 result differs from the checked replay")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("author", type=Path, help="directory containing Wang's sources")
    parser.add_argument("statement", type=Path, help="Left to Solve tournament statement")
    parser.add_argument("output", type=Path, help="fresh .lean file")
    parser.add_argument("--parent", type=Path, help="also check H2 in this R1 reduction")
    args = parser.parse_args()
    data = replay(args.author, args.statement)
    digest = sha256(data).hexdigest()
    if digest != "ab2ce2d25d590a8dfe4a5ffc4303b2bbd35588f94ec10d29e6bfbe6ffb0040cd":
        raise ValueError("assembled file differs from the checked replay")
    if args.parent is not None:
        data = specialize(data, args.parent)
        digest = sha256(data).hexdigest()
    with args.output.open("xb") as out:
        out.write(data)
    print(digest, args.output)


if __name__ == "__main__":
    main()
