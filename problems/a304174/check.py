"""Rebuild the signed A304174 step and a lower bound for counterexamples.

Use lake env under Lean and Mathlib v4.33.1. Supply --source DIR to read
the pinned statement and reductions from a local checkout. Use --kernel
to replay each compiled module against just its imported dependencies.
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
PIN = "b2295596273515e32662b5fb237d08d7ab6a0989"
ROOT = "oeis-a304174"
UPSTREAM = {
    "statements/oeis-a304174.lean": "1ccd4aa4bad836761833872e0cb4b5cbab9c810f",
    "reductions/oeis-a304174.R1.lean": "c224a11cb8f11a284ef5a99174982a5079eeca7a",
    "reductions/oeis-a304174.R1.H2.R1.lean": "064ed0efe52382bb35a22aa67585b70611a9bbff",
    "reductions/oeis-a304174.R1.H2.R1.H2.R2.lean": "ddea6e6f80379e0fed7270e7e37202bbed501a49",
}
PROOF = PROJECT / "proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean"
SHA256 = "7757c375d0b5dfb9b0a81b13e01d212b031e66e45078d04b41128944d0a45574"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def prerequisites(source):
    for path, digest in UPSTREAM.items():
        if source is None:
            url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}/{path}"
            with urlopen(url, timeout=60) as response:
                data = response.read()
        else:
            data = (source / path).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != digest:
            raise ValueError(f"Unexpected blob for {path}")
        text = data.decode()
        module = re.sub(r"[.-]", "_", Path(path).stem)
        if path.startswith("statements/"):
            # Keep all definitions. Replace the unproved root by a proposition.
            claim = """    ∀ n k : ℕ, 1 ≤ n → T^[k] n = 1 → (∀ j < k, T^[j] n ≠ 1) →
      (2 : ℚ) ^ halvings n k / ((3 : ℚ) ^ (k - halvings n k) * n) ≤
        (2 : ℚ) ^ 61 / ((3 : ℚ) ^ 32 * 993)"""
            old = f"theorem main :\n{claim} := by\n  sorry\n"
            if text.count(old) != 1:
                raise ValueError("Unexpected root")
            text = text.replace(old, f"def claim : Prop :=\n{claim}\n")
            yield "OMAStatements/S_" + module, text
        else:
            goal = "type_of% @OMA.S_oeis_a304174.main"
            if text.count(goal) != int(path.endswith(f"{ROOT}.R1.lean")):
                raise ValueError("Unexpected reduction reference")
            yield "OMAReductions/R_" + module, text.replace(goal, "OMA.S_oeis_a304174.claim")


def replay(work, source, kernel):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"Wrong toolchain {version}")
    print(version, flush=True)
    env = dict(os.environ, MIMALLOC_PURGE_DELAY="0", LEAN_NUM_THREADS="2", CAP_GB="7")
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    ])
    proof = PROOF.read_bytes()
    if hashlib.sha256(proof).hexdigest() != SHA256:
        raise ValueError("Proof differs from receipt 222854")
    modules = dict(prerequisites(source))
    modules["Signed"] = proof.decode()
    for name in ("Weights", "Left", "Path", "Delay", "Tiny", "Record"):
        modules[name] = (HERE / f"{name}.lean").read_text()
    modules["Audit"] = """import Record
#print axioms OMA.solution
#print axioms CRecord.sharp
#print axioms CRecord.extremizers
#print axioms LongPath.powers_ok
#print axioms LongPath.cert
#print axioms LongPath.total_cost
#print axioms LongPath.Piece.spread
#print axioms LongPath.paste
#print axioms LongPath.tiny_ok
#print axioms LongPath.alternative
#print axioms LongPath.family
#print axioms LongPath.at_record
#print axioms LongPath.threshold
"""
    for name, text in modules.items():
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        path = work / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        print(f"Compiling {name}", flush=True)
        proc = subprocess.run(
            [str(PROJECT / "scripts/capped.sh"), "timeout", "1800", "lean",
             "-o", f"{name}.olean", f"{name}.lean"],
            cwd=work, env=env, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)$", text, re.MULTILINE):
            short = {"LongPath.cert", "LongPath.powers_ok", "LongPath.tiny_ok"}
            expected = "[propext]" if decl in short else AXIOMS
            if f"'{decl}' depends on axioms: {expected}" not in proc.stdout.splitlines():
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
    if kernel:
        # Keep the working set bounded by replaying one module at a time.
        for name in modules:
            target = name.replace("/", ".")
            proc = subprocess.run(
                [str(PROJECT / "scripts/capped.sh"), "timeout", "1800",
                 "leanchecker", "-v", target],
                cwd=work, env=env, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if f"replaying {target}" not in proc.stdout.splitlines():
                raise RuntimeError(f"No kernel replay for {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA sources")
    parser.add_argument("--kernel", action="store_true", help="replay each module with leanchecker")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a304174-") as tmp:
        replay(Path(tmp), args.source, args.kernel)
