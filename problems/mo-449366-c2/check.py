"""Replay the signed disproof and the interpolation results.

Run under lake env with Lean and Mathlib v4.33.1. Supply --source DIR to
use the pinned OMA statement from a local checkout instead of GitHub.
Use --kernel to run leanchecker on each module against its imports.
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
PIN = "6fd7981c20ff6c57c200312da656849f1d420cb3"
PATH = "statements/mo-449366-c2.lean"
BLOB = "6725ad111e4e190a48ae2df8eccc5a8ea6230d44"
PROOF = PROJECT / "proofs/mo-449366-c2.lean"
SHA256 = "2e031caa177fc3ab2dec99efea65c338d32ce26cbee2ebb67988294077ed700d"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def statement(source):
    if source is None:
        url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}/{PATH}"
        with urlopen(url, timeout=60) as response:
            data = response.read()
    else:
        data = (source / PATH).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != BLOB:
        raise ValueError("Unexpected statement blob")
    claim = "JensenProfile id ∨ JensenProfile (fun p => 1 / p)"
    old = f"theorem main : {claim} := by\n  sorry\n"
    text = data.decode()
    if text.count(old) != 1:
        raise ValueError("Unexpected goal")
    # The original statement becomes a proposition with no assumed proof.
    return text.replace(old, f"def claim : Prop := {claim}\n")


def replay(work, source, kernel=False):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"Wrong toolchain: {version}")
    print(version, flush=True)
    env = dict(os.environ, MIMALLOC_PURGE_DELAY="0", LEAN_NUM_THREADS="2", CAP_GB="7")
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p
    ])
    proof = PROOF.read_bytes()
    if hashlib.sha256(proof).hexdigest() != SHA256:
        raise ValueError("Proof differs from receipt 219972")
    src = proof.decode()
    goal = "type_of% @OMA.S_mo_449366_c2.main"
    if src.count(goal) != 1:
        raise ValueError("Unexpected goal in proof")
    clean = src.replace(goal, "OMA.S_mo_449366_c2.claim")
    check = """import OpenRange
example : ¬ (OMA.S_mo_449366_c2.JensenProfile id ∨
    OMA.S_mo_449366_c2.JensenProfile (fun p => 1 / p)) := OMA.disproof
#print axioms TwoPeaks.strict_gap
#print axioms TwoPeaks.impossible
#print axioms OMA.disproof
#print axioms SharpL1.upper
#print axioms SharpL1.row_two
#print axioms SharpL1.near
#print axioms SharpL1.iff_bound
#print axioms SharpL1.exact_threshold
#print axioms ExactMidpoint.obstruction
#print axioms ExactMidpoint.test_periodic
#print axioms ExactMidpoint.classification
#print axioms ExactMidpoint.witness
#print axioms ExactMidpoint.profiles
#print axioms ExactMidpoint.every_order
#print axioms ExactMidpoint.violates
#print axioms ExactMidpoint.simultaneous_iff
#print axioms ExactMidpoint.signed_gap
#print axioms ExactMidpoint.directional
#print axioms ExactMidpoint.all_orders
#print axioms ExactMidpoint.one_input
#print axioms ExactMidpoint.strict_two
#print axioms ExactMidpoint.strict_orders
#print axioms ExactMidpoint.ratio_limit
#print axioms ExactMidpoint.sharp_two
#print axioms Plane.hessian
#print axioms Plane.op_bound
#print axioms Plane.second
#print axioms Plane.curvature
#print axioms Plane.gap_eventually
#print axioms Plane.plane_witness
#print axioms Plane.impossible_at_two
#print axioms Plane.strip_limit
#print axioms Plane.transport
#print axioms Plane.plane_orders
#print axioms Plane.every_p
#print axioms Plane.all_coordinates
#print axioms Tilt.tensor_bound
#print axioms Tilt.tensor_lower
#print axioms Tilt.combined
#print axioms Tilt.tensors
#print axioms Tilt.exceptional
#print axioms Tilt.mass_lo
#print axioms Tilt.eventual_hi
#print axioms Tilt.core
#print axioms Tilt.axis_limit
#print axioms Tilt.boxes
#print axioms Tilt.two_orders
#print axioms Tilt.every_chord
#print axioms Tilt.every_profile
#print axioms Mixed.varies
#print axioms Mixed.neighborhood
#print axioms Mixed.reject
#print axioms Mixed.strict_scale
#print axioms Mixed.mixed
#print axioms Mixed.thin
#print axioms Mixed.uncountable
#print axioms Mixed.interior
#print axioms Mixed.open_range
#print axioms Mixed.no_profile
#print axioms Mixed.neither
"""
    modules = {"OMAStatements/S_mo_449366_c2": statement(source),
               "Peaks": clean}
    for name in ("Upper", "Tent", "Row", "Threshold", "Variation", "Passage",
                 "Midpoint", "Orders", "Envelope", "Waves", "Tight",
                 "Plane", "Margin", "Integrate", "Grid", "Dimensions", "Cylinder",
                 "Strip", "Fixed", "Tensor", "Expansion", "Projection",
                 "Modes", "Frequency", "Mass", "Choose", "Edges", "Rectangles",
                 "Box", "AllOrders", "EveryProfile",
                 "Varies", "Gap", "Scaling", "Cells", "Interior", "OpenRange"):
        modules[name] = (HERE / f"{name}.lean").read_text()
    modules["Audit"] = check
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
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)$", text, re.MULTILINE):
            if f"'{decl}' depends on axioms: {AXIOMS}" not in proc.stdout.splitlines():
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
    if kernel:
        # Keep the working set bounded by replaying one module at a time.
        for name in modules:
            target = name.replace("/", ".")
            proc = subprocess.run(
                [str(PROJECT / "scripts/capped.sh"), "timeout", "1800",
                 "leanchecker", "-v", target],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            if f"replaying {target}" not in proc.stdout.splitlines():
                raise RuntimeError(f"No kernel replay for {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="directory with the pinned OMA statement")
    parser.add_argument("--kernel", action="store_true", help="replay each module with leanchecker")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mo449366-") as tmp:
        replay(Path(tmp), args.source, args.kernel)
