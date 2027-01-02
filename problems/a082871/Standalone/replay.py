"""Rebuild the A082871 single-file candidate from a Lean 4.33.1 lake env."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
PIN = "d77f5e8e650a80262e158d932f2cb90333304e76"
STATEMENT = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}/statements/oeis-a082871.lean"
STATEMENT_HASH = "5ae1f725be6d4016c202002ffbfc19aac6fb9f69ec90607977e78444c2bf5ccb"
SOLUTION_HASH = "9daa5faefa717042df18c1a64a651a01f2f42a80d9361de3b6a49abf0cc3ff05"
EXPECTED = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"


def replay(work, source, statement, isolated):
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    env["LEAN_NUM_THREADS"] = "2"
    env["MIMALLOC_PURGE_DELAY"] = "0"
    cap = [str(PROJECT / "scripts/capped.sh"), "timeout", "1800", "lean", "-j2"]
    if statement is None:
        with urlopen(STATEMENT, timeout=60) as response:
            data = response.read()
    else:
        data = statement.read_bytes()
    if sha256(data).hexdigest() != STATEMENT_HASH:
        raise ValueError("Unexpected Left to Solve statement")
    stem = "OMAStatements/S_oeis_a082871"
    (work / "OMAStatements").mkdir()
    (work / f"{stem}.lean").write_bytes(data)
    proof = work / "oeis-a082871.lean"
    get = [sys.executable, str(HERE / "assemble.py")]
    if source is not None:
        get.extend(["--source", str(source)])
    subprocess.run([*get, str(proof)], check=True)
    if sha256(proof.read_bytes()).hexdigest() != SOLUTION_HASH:
        raise ValueError("Unexpected candidate")
    if proof.read_bytes() != (HERE / proof.name).read_bytes():
        raise ValueError("Stored and regenerated candidates differ")
    # Compile the exact question, including its original placeholder.
    subprocess.run([*cap, "-o", f"{stem}.olean", f"{stem}.lean"], env=env, cwd=work, check=True)
    (work / "Audit.lean").write_bytes(proof.read_bytes() + b"\n#print axioms OMA.solution\n")
    if isolated:
        # Match the platform's solo retry after exceeding the initial 7 GiB.
        env["CAP_GB"] = "13"
    proc = subprocess.run(
        [*cap, "--json", "Audit.lean"], env=env, cwd=work, check=False,
        text=True, stdout=subprocess.PIPE,
    )
    lines = [json.loads(line) for line in proc.stdout.splitlines()]
    for msg in lines:
        print(msg["severity"], msg["data"])
    proc.check_returncode()
    if [m["data"].strip() for m in lines if m["severity"] == "information"] != [EXPECTED]:
        raise RuntimeError("Unexpected axiom report")
    print("Verified", SOLUTION_HASH)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="pinned UnifiedA068869.lean for offline replay")
    parser.add_argument("--statement", type=Path, help="pinned statement for offline replay")
    parser.add_argument("--isolated", action="store_true", help="use the 13 GiB solo retry cap")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.33.1," not in version:
        raise ValueError("Expected Lean v4.33.1")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="a082871-candidate-") as directory:
        replay(Path(directory), args.source, args.statement, args.isolated)
