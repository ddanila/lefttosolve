"""Audit one pinned FiniteObstruction port and two published replay logs.

This is a read-only source comparison. It does not import, compile, or
execute either repository, and assumes the published logs are authentic.
The extractor is specific to these files and backed by exact Git IDs.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path


TARGET = "9a975f6100004c82cbb6f58350138a404f7af9d2"
PATH = "reductions/oeis-a321883.R1.H1.R1.lean"
MODULES = json.loads(Path(__file__).with_name("sources.json").read_text())
NS = "OAI.NumberTheory."
START = re.compile(
    r"^(?:@\[.*?\]\s*)?(?:(?:public|noncomputable|private|protected) )*"
    r"(?:def|class|structure|abbrev|instance|inductive|opaque) ",
    re.M,
)
BLOCK = re.compile(r"^(?:def|class|structure|abbrev|instance|inductive|opaque) "
                   r".*(?:\n(?:[ \t].*|(?=\n)))*", re.M)


def check(test, name):
    if not test:
        raise ValueError(f"Mismatch in {name}")


def pinned(path, oid):
    data = path.read_bytes()
    check(hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == oid, path)
    return data.decode()


def declarations(text):
    """Extract data declarations and indented continuations in this specific port."""
    while "/-" in text:
        text, changes = re.subn(r"/-(?:(?!/-|-/).)*-/", "", text, flags=re.S)
        check(changes, "comment syntax")
    text = re.sub(r"--.*", "", text)
    text = START.sub(lambda m: m.group().split()[-1] + " ", text)
    return [" ".join(part.split()) for part in BLOCK.findall(text)]


def compare(module, source, port):
    old, new = declarations(source), declarations(port)
    aliases = [line for line in new if line.startswith("instance inst_")]
    new = [line for line in new if line not in aliases]
    attrs = re.findall(r"^attribute \[instance\] (.*(?:\n  .*)*)", source, re.M)
    fields = [s for attr in attrs for s in attr.split() if s.startswith(("Seed.", "LooseProbeData."))]
    check([a.split(" := @")[-1] for a in aliases] ==
          [NS + "ABC." + name for name in fields], module + " instance projections")
    check(len(old) == len(new), module + " declaration count")
    changes = []
    for left, right in zip(old, new):
        if left == right:
            continue
        check(module == "ABC.Witt.Vec", module)
        if left.startswith("opaque setup "):
            # The type is itself a subtype. Avoid splitting at its inner letI.
            typ, value = left.removeprefix("opaque setup : ").rsplit(" := ", 1)
            expected = (f"def setup : {typ} := Classical.choose "
                        f"(show ∃ _ : {typ}, True from ⟨{value}, trivial⟩)")
            check(right == expected, "ring witness")
            changes.append("setup")
        elif left.startswith("def map "):
            check(left.replace("ext j;", "apply W.ext; intro j;") == right, "slot map")
            changes.append("map")
        else:
            raise ValueError(left[:80])
    check(changes == (["setup", "map"] if module == "ABC.Witt.Vec" else []), module)
    return len(old), len(aliases)


def check_logs(logs):
    names = (logs / "modules.txt").read_text().splitlines()
    check(len(names) == len(set(names)) == 1189, "module roster")
    check({NS + name for name in MODULES} <= set(names), "required modules")
    for name in ("replay-results.txt", "l4l-results.txt"):
        lines = [line.split() for line in (logs / name).read_text().splitlines()]
        check(len(lines) == len(names) and all(len(row) == 3 and row[1] == "ok" for row in lines)
              and {row[0] for row in lines} == set(names), name)


def audit(target, sources, logs):
    check_logs(logs)
    text = pinned(target / PATH, TARGET)
    parts = re.split(r"^-- === MOD: OAI\.NumberTheory\.(.*?) ===\n", text, flags=re.M)
    modules = dict(zip(parts[1::2], parts[2::2]))
    check(len(parts) == 25 and set(modules) == set(MODULES) - {"ABC.FiniteObstruction"},
          "included modules")
    check("def H1 : Prop :=\n  OAI.NumberTheory.ABC.FiniteObstruction\n" in text, "H1")
    total = extra = 0
    for name, oid in MODULES.items():
        path = Path("lean/OAI/NumberTheory", name.replace(".", "/") + ".lean")
        original, verified = [pinned(root / path, oid) for root in sources]
        check(original == verified, name)
        if name == "ABC.FiniteObstruction":
            check("public theorem finite_obstruction : FiniteObstruction :=\n"
                  "  Assembly.reduction Cost.no_transport" in original, "theorem")
        else:
            count, aliases = compare(name, original, modules[name].split("namespace OMA.")[0])
            total += count
            extra += aliases
    check((total, extra) == (119, 12), "declaration totals")
    print("Both replay logs list the same 1,189 successful modules.")
    print("13 source blobs match both pins. 119 declarations and 12 instance aliases checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path, help="open-math-agents checkout")
    parser.add_argument("sources", type=Path, nargs=2, help="two openai/math checkouts")
    parser.add_argument("logs", type=Path, help="directory with the three MIT log files")
    args = parser.parse_args()
    audit(args.target, args.sources, args.logs)
