"""Replay the conditional A269043 theorem under Lean and Mathlib v4.33.1.

Use --source DIR to supply a local OMA checkout or just the five pinned
files. The default fetches each blob directly from GitHub. All generated
modules are built in a private temporary directory.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
PIN = "fa218cc2a7a0fc3800750fc9267ebbe76f1806b0"
UPSTREAM = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}"
ROOT = "oeis-a269043"
INPUTS = {
    "OMAStatements/S_oeis_a269043": (
        f"statements/{ROOT}.lean", "1c0af42ab1e072bc3ade34b02a76f53ad26c3f99"),
    "OMAReductions/R_oeis_a269043_R1": (
        f"reductions/{ROOT}.R1.lean", "7659599274cb2057fd221da7142f9e27bbdeecfd"),
    "OMAReductions/R_oeis_a269043_R1_H2_R1": (
        f"reductions/{ROOT}.R1.H2.R1.lean", "f5fe542ae204b3cbcb81f383cc469a49305010e1"),
    "Small": (f"proofs/{ROOT}.R1.H1.lean", "2b82ba97135002c62df5869941155f94651ccdda"),
    "Middle": (f"proofs/{ROOT}.R1.H2.R1.H1.lean", "577bcf6139ce867492383139a60d28033e1ed663"),
}
COMPANIONS = ("Comparison", "Assembly")
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def replace_one(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return src.replace(old, new)


def dependency(path, blob, source):
    if source is None:
        with urlopen(f"{UPSTREAM}/{path}", timeout=60) as response:
            data = response.read()
    else:
        data = (source / path).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != blob:
        raise ValueError(f"Wrong OMA source for {path}")
    src = data.decode()
    if path.startswith("statements/"):
        # Keep each unproved claim only as a proposition.
        src = replace_one(src, "theorem main :\n", "def main : Prop :=\n")
        src = replace_one(src, " := by\n  sorry\n", "\n")
    if path == "reductions/oeis-a269043.R1.lean":
        src = replace_one(src, "type_of% @OMA.S_oeis_a269043.main", "OMA.S_oeis_a269043.main")
    if path.startswith("proofs/"):
        name = "small" if path.endswith(".R1.H1.lean") and path.count(".R1") == 1 else "middle"
        src = replace_one(src, "theorem OMA.solution :", f"theorem OMA.{name} :")
        src += f"\n#print axioms OMA.{name}\n"
    return src


def replay(work, source):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"Wrong toolchain: {version}")
    print(version, flush=True)
    env = dict(os.environ, MIMALLOC_PURGE_DELAY="0", LEAN_NUM_THREADS="2", CAP_GB="7")
    # 'lake env' may use relative paths. Resolve them before changing the cwd.
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    ])
    modules = {name: dependency(*args, source) for name, args in INPUTS.items()}
    for name in COMPANIONS:
        modules[name] = (HERE / f"{name}.lean").read_text()
    checked = set()
    for name, src in modules.items():
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        path = work / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(src)
        print(f"Compiling {name}", flush=True)
        proc = subprocess.run(
            [str(PROJECT / "scripts/capped.sh"), "timeout", "1800",
             "/usr/bin/time", "-f", "seconds %e RSS-KiB %M", "lean",
             "-o", f"{name}.olean", f"{name}.lean"],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)$", src, re.MULTILINE):
            if f"'{decl}' depends on axioms: {AXIOMS}" not in proc.stdout.splitlines():
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
            checked.add(decl)
    required = {"ReflectedComparison.lower", "ReflectedComparison.upper",
                "ReflectedComparison.assemble", "OMA.small", "OMA.middle",
                "ReflectedComparison.conditional"}
    if not required <= checked:
        raise RuntimeError(f"Missing declarations: {sorted(required - checked)}")
    print(f"Checked {len(modules)} modules and {len(checked)} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a269043-") as tmp:
        replay(Path(tmp), args.source)
