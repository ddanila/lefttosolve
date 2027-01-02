"""Replay the classification in a built, pinned Brocard–Ramanujan checkout.

From the external project root use lake env python3 /path/to/this/check.py.
Supply --kernel for a replay of every local module, and --nanoda for
independent checking of the full theorem and the weighted estimates.
Supply --export PATH to retain the complete export in a new file.
"""
import argparse
import json
import os
import re
import subprocess
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
BROCARD = "9c2d21b18d18ce0e1aa0b62305a7be5f032c8985f63b9daa3301153dfd3dc0af"
MODULES = ["Binomial", "Long", "Short", "Basics", "Finite", "Product", "Interior", "Edge", "Classification"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def verify():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if VERSION not in version:
        raise ValueError("Expected Lean v4.36.0")
    files = sorted(p for p in Path(".").rglob("*.lean") if ".lake" not in p.parts)
    digest = sha256(b"".join(str(p).encode() + b"\0" + sha256(p.read_bytes()).digest() for p in files))
    if len(files) != 861 or digest.hexdigest() != BROCARD:
        raise ValueError("Run from the root of the unmodified Brocard checkout")
    print("Matched 861 Lean sources in the pinned dependency", flush=True)


def check(work, kernel, export, nanoda):
    env = os.environ.copy()
    # Resolve relative Lake paths in the original working directory.
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    env["LEAN_NUM_THREADS"] = "2"
    env["MIMALLOC_PURGE_DELAY"] = "0"
    cap = [str(PROJECT / "scripts/capped.sh"), "timeout", "1800"]

    def run(*cmd):
        print(*cmd, flush=True)
        proc = subprocess.run(
            [*cap, *cmd], cwd=work, env=env, text=True, check=False,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        return proc.stdout.splitlines()

    for name in MODULES:
        path = HERE / f"{name}.lean"
        text = path.read_text()
        if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|run_tac)\b", text):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        (work / path.name).write_text(text)
        log = run("lean", "-o", f"{name}.olean", path.name)
        for decl in re.findall(r"^#print axioms (\S+)$", text, re.MULTILINE):
            full = "FactorialSquares.edge" if decl == "edge" else decl
            if f"'{full}' depends on axioms: {AXIOMS}" not in log:
                raise RuntimeError(f"Missing or unexpected axiom report for {full}")
    if kernel:
        for name in MODULES:
            if f"replaying {name}" not in run("leanchecker", "-v", name):
                raise RuntimeError(f"No kernel replay for {name}")
    if export or nanoda:
        export = export.resolve() if export else work / 'complete.ndjson'
        names = ["long_gap", "weighted", "large_prime", "interior"]
        cmd = [
            "leanexport", "Classification", "--", "OMA.S_oeis_a082871.main",
            *("FactorialSquares." + n for n in names),
        ]
        with export.open("xb") as sink:
            subprocess.run([*cap, *cmd], cwd=work, env=env, check=True, stdout=sink)
        print(f"Exported {export.stat().st_size} bytes", flush=True)
    if nanoda:
        opts = {
            "export_file_path": str(export),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_success_message": True,
        }
        cfg = work / "nanoda.json"
        cfg.write_text(json.dumps(opts))
        log = run("nanoda_bin", str(cfg))
        if not any(re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", line) for line in log):
            raise RuntimeError("No nanoda acceptance message")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true")
    parser.add_argument("--nanoda", action="store_true")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    verify()
    with tempfile.TemporaryDirectory(prefix="a082871-") as tmp:
        check(Path(tmp), args.kernel, args.export, args.nanoda)
