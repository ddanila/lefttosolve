#!/usr/bin/env python3
"""Check the frozen A389335 evidence and emit the conditional Lean implication."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

REVISION = "76eb2acc6d9888f388fe8d6e65523c21ba123f00"
MANIFEST = "6a2a165e81348395a764a7a4b3a8864befb6365087f40467b9f462d48b059af0"
STATEMENT = "5d6d28ce7e0b90b5843467bb4575fb69123e7f14aa85cf2b52292af6e8426bc3"
JOB_SHA = "acddfc57b858fd93f059747e09de4695e1322c357c567f9822fdb6237ee97af9"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def check_package(base):
    paths = sorted((base / "lean/Erdos556").rglob("*.lean"))
    names = [path.relative_to(base).as_posix() for path in paths]
    require(len(names) == 169, "expected the 169 Erdos556 modules")
    rows = (f"{digest(p.read_bytes())}  {n}\n" for p, n in zip(paths, names, strict=True))
    require(digest("".join(rows).encode()) == MANIFEST, "changed module manifest")
    return {name.removeprefix("lean/")[:-5].replace("/", ".") for name in names}


def check_log(log, modules):
    """Match the original GitHub job, including the complete leanchecker replay list."""
    lines = [line.partition(" ")[-1] for line in log.decode("utf-8-sig").splitlines()]
    require(REVISION in lines, "wrong revision")
    status = {"declarations": 165594, "modules": 169, "theorems": 163762,
              "main_axioms": ["propext", "Classical.choice", "Quot.sound"]}
    summaries = [json.loads(x.split("ALL-OWNED-SUMMARY ", 1)[1])
                 for x in lines if x.startswith("ALL-OWNED-SUMMARY ")]
    require(status in summaries, "missing or changed axiom audit")
    for thm in ("erdos_556", "erdos_556_int", "erdos_556_witness"):
        term = f"'Erdos556.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(any(x.endswith(term) for x in lines), f"axioms changed for {thm}")
    replays = [x.removeprefix("replaying ") for x in lines
               if x.startswith("replaying Erdos556.")]
    require(len(replays) == len(modules) and set(replays) == modules, "replay list differs")
    require("replaying Erdos556" in lines, "wrapper replay missing")
    require(any(x.endswith("[OK] erdos/erdos-556/verify.py passed!") for x in lines),
            "supplement check missing")
    require(digest(log) == JOB_SHA, "different GitHub log bytes")


def emit(base, statement, template):
    raw = statement.read_bytes()
    require(digest(raw) == STATEMENT, "wrong OMA statement")
    prefix, declaration = raw.decode().split("theorem main :")
    target = declaration.split(":= by", 1)[0].strip()
    spec = (base / "lean/Erdos556/Spec.lean").read_text()
    bridge = template.read_text()
    require(bridge.count("-- TARGET") == 1, "wrong target placeholder")
    original = prefix + "end OMA.S_oeis_a389335\n\n"
    return original + spec + "\n" + bridge.replace("-- TARGET", target + " := by")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="directory containing lean/Erdos556/")
    parser.add_argument("statement", type=Path, help="OMA statements/oeis-a389335.lean")
    parser.add_argument("--log", type=Path, help="raw public GitHub job 151997573708 log")
    args = parser.parse_args()
    modules = check_package(args.package)
    if args.log:
        check_log(args.log.read_bytes(), modules)
        print("Matched the public replay and all 169 modules.", file=sys.stderr)
    else:
        print("Matched the module manifest. No public log supplied.", file=sys.stderr)
    sys.stdout.write(emit(args.package, args.statement, Path(__file__).with_name("Bridge.lean.in")))


if __name__ == "__main__":
    main()
