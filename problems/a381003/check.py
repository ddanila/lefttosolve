"""Replay the A381003 extension test and prefix certificate under Lean and Mathlib v4.33.1.

Use --source DIR to provide a local OMA checkout or a directory with just
the listed pinned inputs. The default fetches each pinned blob from GitHub.
No checkout or upstream statement is modified.
"""
import argparse
import hashlib
import os
import re
import subprocess
import tempfile
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
PIN = "672bb61b9b7aaf84169307998ef0ad935687dbdb"
UPSTREAM = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}"
SIGNED = PROJECT / "proofs/oeis-a381003.R1.H1.R1.H1.lean"
DIGEST = "61798c6779edfcb442b3cb207e5834f8d3cb1dd5ea77fbef85f694bf554e0cf1"
TABLE = "df0ba707fd582baf4294729d9215bcb2bd361299c54b1f79512d60b214fb40ab"
INPUTS = {
    "OMAStatements/S_oeis_a381003": (
        "statements/oeis-a381003.lean", "98dbcbe18aec666b50c56ef9d7f29d6e23ff0f2d"),
    "OMAReductions/R_oeis_a381003_R1": (
        "reductions/oeis-a381003.R1.lean", "f8b12a1d7c45e477d88dfe4068d7096e892dd7e3"),
    "OMAReductions/R_oeis_a381003_R1_H1_R1": (
        "reductions/oeis-a381003.R1.H1.R1.lean", "8efc7042fe44d282a15ae3acf37b9abef42153e0"),
}
COMPANIONS = ("Engine", "Saturate", "Compute", "Values", "Coding", "Fourth", "Driver",
              "Prefix", "Proposed", "Packed", "Batches", "Verified", "Reject")
GENERATED = {
    "Packed": "0ebe3683ef2a4f45ec03125ae1d83ac8c9d32057092452a217c369776cd5a544",
    "Batches": "90b89e7fc1ac7913bbdf29fac1fbab6e68d338560c3ef99b3177d5bf42fb7778",
}
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def replace_one(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return src.replace(old, new)


def dependency(name, source):
    path, blob = INPUTS[name]
    if source is None:
        with urlopen(f"{UPSTREAM}/{path}", timeout=60) as response:
            data = response.read()
    else:
        data = (source / path).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != blob:
        raise ValueError(f"Wrong OMA source for {path}")
    src = data.decode()
    if path.startswith("statements/"):
        # The root is a definition, never a proof or assumption.
        claim = "∀ b : ℕ → ℕ, LexLeast b → ∀ n, 1 < n → b n < n"
        src = replace_one(src, f"theorem main : {claim} := by\n  sorry\n",
                          f"def main : Prop := {claim}\n")
    if path == "reductions/oeis-a381003.R1.lean":
        src = replace_one(src, "type_of% @OMA.S_oeis_a381003.main", "OMA.S_oeis_a381003.main")
    return src


def replay(work, source, table):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"Wrong toolchain: {version}")
    print(version, flush=True)
    env = dict(os.environ, MIMALLOC_PURGE_DELAY="0", LEAN_NUM_THREADS="2", CAP_GB="7")
    # 'lake env' may use relative paths. Resolve them before changing the cwd.
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    ])
    proof = SIGNED.read_bytes()
    if hashlib.sha256(proof).hexdigest() != DIGEST:
        raise ValueError("Signed proof differs from receipt 216105")
    modules = {name: dependency(name, source) for name in INPUTS}
    modules["Window"] = proof.decode()
    # The generator supplies data and decidable statements. Every check
    # runs in the Lean kernel, including the comparison to Proposed.
    capped = [str(PROJECT / "scripts/capped.sh"), "timeout", "1800"]
    subprocess.run(capped + ["python3", str(HERE / "generate.py"), "--out", str(work)],
                   cwd=work, env=env, check=True)
    if (work / "Proposed.lean").read_bytes() != (HERE / "Proposed.lean").read_bytes():
        raise ValueError("Generator did not reproduce the proposed digits")
    for name in COMPANIONS:
        base = work if name in GENERATED else HERE
        data = (base / f"{name}.lean").read_bytes()
        if name in GENERATED and hashlib.sha256(data).hexdigest() != GENERATED[name]:
            raise ValueError(f"Different generated proof data in {name}")
        modules[name] = data.decode()
    modules["Recheck"] = "import Window\n#print axioms OMA.solution\n#print axioms Chains.window_iff\n"
    checked = set()
    for name, src in modules.items():
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        path = work / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(src)
        print(f"Compiling {name}", flush=True)
        emit = ["-c", f"{name}.c"] if table and name in ("Engine", "Driver") else []
        proc = subprocess.run(
            [str(PROJECT / "scripts/capped.sh"), "timeout", "1800", "lean",
             *emit, "-o", f"{name}.olean", f"{name}.lean"],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)$", src, re.MULTILINE):
            if f"'{decl}' depends on axioms: {AXIOMS}" not in proc.stdout.splitlines():
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
            checked.add(decl)
    required = {"OMA.solution", "Chains.window_iff", "A381003.propagate_iff",
                "A381003.Seed.characterize", "A381003.least_iff", "A381003.exists_unique",
                "A381003.bound_digit", "A381003.visit_eq", "A381003.first_eq",
                "A381003.simultaneous", "A381003.cofinite", "A381003.forced_iff",
                "A381003.Seed.coding", "A381003.Node.first_difference",
                "A381003.Seed.coding_zero", "A381003.all_zero", "A381003.fourth",
                "A381003.Prefix.Cert.least", "A381003.Prefix.Cert.envelope",
                "A381003.Prefix.exact_prefix", "A381003.Prefix.sharp",
                "A381003.Prefix.half", "A381003.Prefix.strict",
                "A381003.Prefix.examples", "A381003.Prefix.table"}
    if checked != required:
        raise ValueError(f"Unexpected axiom audit differences {checked ^ required}")
    print(f"Checked {len(modules)} modules and {len(checked)} axiom reports.")
    if table is not None:
        data = table.read_bytes()
        if hashlib.sha256(data).hexdigest() != TABLE:
            raise ValueError("The reference file is different from the one tested")
        subprocess.run(capped + ["python3", str(HERE / "generate.py"),
                                 "--table", str(table.resolve())], cwd=work, env=env, check=True)
        subprocess.run(capped + ["leanc", "-O3", "Engine.c", "Driver.c", "-o", "series"],
                       cwd=work, env=env, check=True)
        result = subprocess.run(capped + ["./series", "10001"], cwd=work, env=env,
                                check=True, stdout=subprocess.PIPE)
        if result.stdout != data:
            raise ValueError("Generated terms disagree with the reference file")
        print("Matched the 10,001 reference terms byte for byte.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA files")
    parser.add_argument("--table", type=Path, help="also compile and compare with b381003.txt")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a381003-") as tmp:
        replay(Path(tmp), args.source, args.table)
