"""Rebuild the signed A394657 step and the independent counting results.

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
PIN = "9f29308c4178ec7712380c99e404611d91746384"
ROOT = "oeis-a394657"
UPSTREAM = {
    "statements/oeis-a394657.lean": "3ed56442674e4bcc64e34ad8dab030402ec96ce1",
    "reductions/oeis-a394657.R1.lean": "504fcc884369f8be58300b7f89afd35b763458a3",
    "reductions/oeis-a394657.R1.H2.R1.lean": "e7dad77b1e7eec3b22e3114ac6053142d2105969",
    "reductions/oeis-a394657.R1.H2.R1.H2.R1.lean": "b5324fdf0a5d7cd541e441922402906a78b0f55a",
}
PROOF = PROJECT / "proofs/oeis-a394657.R1.H2.R1.H2.R1.H1.lean"
SHA256 = "2a18f25ca51de6a6efb8a9c6074c2f147b2aadedeaaad43a06e1c9d3653da1d1"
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
            claim = """    ∀ n : ℕ, 3 ≤ n →
      ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n"""
            old = f"theorem main :\n{claim} := by\n  sorry\n"
            if text.count(old) != 1:
                raise ValueError("Unexpected root")
            text = text.replace(old, f"def claim : Prop :=\n{claim}\n")
            text = text.replace("body remains `sorry` pending human review.", "body is omitted here.")
            yield "OMAStatements/S_" + module, text
        else:
            goal = "type_of% @OMA.S_oeis_a394657.main"
            if text.count(goal) != int(path.endswith(f"{ROOT}.R1.lean")):
                raise ValueError("Unexpected reduction reference")
            yield "OMAReductions/R_" + module, text.replace(goal, "OMA.S_oeis_a394657.claim")


def replay(work, source, kernel, extended):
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
        raise ValueError("Proof differs from receipt 222323")
    modules = dict(prerequisites(source))
    modules["Signed"] = proof.decode()
    for name in ("Pack", "Spread", "Count", "Threshold", "Verified", "Counts", "Resilience"):
        modules[name] = (HERE / f"{name}.lean").read_text()
    imports = "import Resilience\n"
    check = """#print axioms OMA.solution
#print axioms SmoothJumps.least
#print axioms SmoothJumps.exact_at
#print axioms PairDigits.square_pack
#print axioms PairDigits.exact_count
#print axioms PairDigits.hit
#print axioms PairDigits.verified
#print axioms PairDigits.bound_and_equality
#print axioms PairDigits.deletion_number
#print axioms PairDigits.resilience
"""
    if extended:
        from extend import build
        modules["Extended"] = build()
        imports += "import Extended\n"
        check += """#print axioms Beyond.bound
#print axioms Beyond.sharp
#print axioms Beyond.exact_at
#print axioms Beyond.least
"""
    modules["Audit"] = imports + check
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
            expected = "[propext]" if decl == "PairDigits.verified" else AXIOMS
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
    parser.add_argument("--extended", action="store_true", help="add the longer generated certificate")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a394657-") as tmp:
        replay(Path(tmp), args.source, args.kernel, args.extended)
