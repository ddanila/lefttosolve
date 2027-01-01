"""Replay the bounded A213525 results under Lean and Mathlib v4.33.1.

Use --source DIR to provide a local OMA checkout or a directory with just
the listed pinned inputs. The default fetches each pinned blob from GitHub.
No checkout or upstream statement is modified.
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
PIN = "185e1d178d643b0dd2bbe3710fd8e23d28528847"
UPSTREAM = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}"
SIGNED = PROJECT / "proofs/oeis-a213525.R1.H2.R1.H4.R1.H3.R1.H1.lean"
DIGEST = "1ee644cda115016dcc3f7c300a82028591d939586280fefb7ab91f37754f1631"
# Keys are module names in the temporary replay directory, with no global substitutions.
INPUTS = {
    "OMAStatements/S_oeis_a213525": (
        "statements/oeis-a213525.lean", "3f3f334338e1be354d3ef7975ea5024cc3470a00"),
    "OMAReductions/R_oeis_a213525_R1": (
        "reductions/oeis-a213525.R1.lean", "ccdc460d1f1ce768b0be15994c05ade53322c8ac"),
    "OMAReductions/R_oeis_a213525_R1_H2_R1": (
        "reductions/oeis-a213525.R1.H2.R1.lean", "b227e73116ef561a5953ea440c7308408a191351"),
    "OMAReductions/R_oeis_a213525_R1_H2_R1_H4_R1": (
        "reductions/oeis-a213525.R1.H2.R1.H4.R1.lean", "17e8ca656546ab6b099467b521dc8f54c7239b77"),
    "OMAReductions/R_oeis_a213525_R1_H2_R1_H4_R1_H3_R1": (
        "reductions/oeis-a213525.R1.H2.R1.H4.R1.H3.R1.lean",
        "9a1a8a62894f75450d305325b1f65767286cfc89"),
    "Listed": (
        "proofs/oeis-a213525.R1.H1.lean", "806a00c272ed69637cc12f774beec2c79fa372de"),
    "Highest": (
        "proofs/oeis-a213525.R1.H2.R1.H1.lean", "6de6374482d7b64e75509de43215ceed728d9ff2"),
    "Orient": (
        "proofs/oeis-a213525.R1.H2.R1.H2.lean", "cafcb46bcba79179574817a42b8071fb3fe6c57b"),
    "Criteria": (
        "proofs/oeis-a213525.R1.H2.R1.H4.R1.H1.lean", "228b7d1e17c8dbc1c49e722bff73fe2243cf7767"),
    "Previous": (
        "proofs/oeis-a213525.R1.H2.R1.H4.R1.H2.lean", "fc760da2ab61c70cac0554c544b94ae3d862eeaf"),
}
COMPANIONS = ("Exceptional", "Interval", "Extended", "Delays")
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
        # Keep precisely the original definitions. Never assume the conjecture.
        src = replace_one(src, "theorem main : S.ncard = 5282 := by\n  sorry\n", "")
    if path == "reductions/oeis-a213525.R1.lean":
        src = replace_one(src, "type_of% @OMA.S_oeis_a213525.main", "S.ncard = 5282")
    if path.startswith("proofs/"):
        src = replace_one(src, "theorem OMA.solution :", f"theorem OMA.solve{name} :")
    if name == "Previous":
        # Same target, smaller search. A set bit still decodes three actual indices.
        src = replace_one(src, "nextMask a (nextMask a 1 k) k", "nextMask a (nextMask a 1 377) 636")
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
    proof = SIGNED.read_bytes()
    if hashlib.sha256(proof).hexdigest() != DIGEST:
        raise ValueError("Signed proof differs from receipt 214864")
    modules = {name: dependency(name, source) for name in INPUTS}
    modules["Signed"] = proof.decode()
    for name in COMPANIONS:
        modules[name] = (HERE / f"{name}.lean").read_text()
    modules["Recheck"] = "import Signed\n#print axioms OMA.solution\n#print axioms NormWindow.unique\n"
    checked = set()
    for name, src in modules.items():
        if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", src):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        path = work / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(src)
        print(f"Compiling {name}", flush=True)
        proc = subprocess.run(
            [str(PROJECT / "scripts/capped.sh"), "timeout", "1800", "lean",
             "-o", f"{name}.olean", f"{name}.lean"],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)$", src, re.MULTILINE):
            if f"'{decl}' depends on axioms: {AXIOMS}" not in proc.stdout.splitlines():
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
            checked.add(decl)
    required = {"OMA.solution", "NormWindow.unique", "Exceptional.isolated",
                "Exceptional.classification", "Exceptional.maximal", "ShortWindow.first43",
                "Nonagonal.count", "Nonagonal.represented", "Nonagonal.list_eq",
                "Nonagonal.largest", "Nonagonal.remains", "Nonagonal.deepest",
                "Nonagonal.delays", "Nonagonal.arbitrary"}
    if checked != required:
        raise ValueError(f"Unexpected axiom audit differences {checked ^ required}")
    print(f"Checked {len(modules)} modules and {len(checked)} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="nonagonal-") as tmp:
        replay(Path(tmp), args.source)
