"""Replay the numerical and general A198245 theorems under Lean and Mathlib v4.33.1.

Use --source DIR to supply a local OMA checkout or just the eight pinned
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
PIN = "a912435ddf7a18e4971ac42068d6bf61572563e0"
UPSTREAM = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}"
PREFIX = "oeis-a198245.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1"
INPUTS = {
    "OMAStatements/S_oeis_a198245": (
        "statements/oeis-a198245.lean", "1e9c4059ba1e6816d459c6009d42140c868a8eb2"),
    "OMAStatements/S_oeis_a267824": (
        "statements/oeis-a267824.lean", "824c4b6576bb3b799d48e1a0fdd69497dff13ddb"),
    "OMAReductions/R_oeis_a198245_R1": (
        "reductions/oeis-a198245.R1.lean", "6dd2b69ca2843a2db1f3f18200910ca881a7bc1d"),
    "OMAReductions/R_oeis_a198245_R1_H2_R1": (
        "reductions/oeis-a198245.R1.H2.R1.lean", "3595e8105c25d4e375959f400559d577fe736c74"),
    "OMAReductions/R_oeis_a198245_R1_H2_R1_H2_R1": (
        "reductions/oeis-a198245.R1.H2.R1.H2.R1.lean", "39955017ff60e8909dba8e305f9f831e5ed83af7"),
}
PROOFS = {
    1: "f7fae5c48b203fc0ee262e6b267873431fb53b1d",
    2: "8b49352a35b8d0c4d436c263adbb51bd59f13631",
    3: "118dbf7bba16810262b000abb9c5ce0cca7f8513",
}
COMPANIONS = ("Intervals", "Products", "Quarters", "Lehmer", "Local", "Criterion",
              "P149", "P241", "P16843", "P2124679", "P2946901", "P16467631", "P17613227",
              "Examples", "Consequences")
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
    if path == "reductions/oeis-a198245.R1.lean":
        src = replace_one(src, "type_of% @OMA.S_oeis_a198245.main", "OMA.S_oeis_a198245.main")
    return src


def prior(source):
    """Expose the proven helpers needed here and drop the final applications."""
    rows = [dependency(f"proofs/{PREFIX}.H{i}.lean", blob, source).splitlines()
            for i, blob in PROOFS.items()]
    periods, screen, transform = rows
    # In H1, keep its whole proof with the local type already written after 'change'.
    periods[51:54] = [
        "theorem periods :",
        periods[52].replace("change ", "  "),
        periods[53] + " := by",
    ]
    blocks = [
        "import OMAStatements.S_oeis_a198245",
        "namespace Prior\nopen OMA.S_oeis_a198245",
        "\n".join(periods[8:]),
        "\n".join(screen[8:67]),
        "\n".join(transform[12:139]),
        "end Prior",
    ]
    src = "\n\n".join(blocks) + "\n"
    src = re.sub(r"^private ((?:noncomputable )?def )", r"\1", src, flags=re.MULTILINE)
    for name in ("screenStep", "signSplit", "pairEven", "formula"):
        src = replace_one(src, f"private theorem {name} ", f"theorem {name} ")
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
    modules["Prior"] = prior(source)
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
    required = {"Vandiver.counterexamples", "Vandiver.finite_step", "Vandiver.separation",
                "Vandiver.residue", "Vandiver.distinct", "Vandiver.window", "Vandiver.radical",
                "Vandiver.squarefree", "Intervals.reciprocal", "Intervals.binomial"}
    if not required <= checked:
        raise RuntimeError(f"Missing declarations: {sorted(required - checked)}")
    print(f"Checked {len(modules)} modules and {len(checked)} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a198245-") as tmp:
        replay(Path(tmp), args.source)
