"""From a Lean / Mathlib v4.33.1 lake env, replay the two standalone results."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def replay(tmp, kernel=True):
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(tmp), *paths])
    env["LEAN_NUM_THREADS"] = "1"
    env["MIMALLOC_PURGE_DELAY"] = "0"
    cap = [str(PROJECT / "scripts/capped.sh"), "timeout", "1800"]

    def run(*cmd):
        print(*cmd, flush=True)
        proc = subprocess.run(
            [*cap, *cmd], cwd=tmp, env=env, text=True, check=False,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        return proc.stdout.splitlines()

    for name in ("One", "Hanson", "Gap"):
        path = HERE / f"{name}.lean"
        text = path.read_text()
        if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|run_tac)\b", text):
            raise ValueError(f"Unexpected declaration or tactic in {name}")
        (tmp / path.name).write_text(text)
        log = run("lean", "-o", f"{name}.olean", path.name)
        for decl in re.findall(r"^#print axioms (\S+)$", text, re.MULTILINE):
            if f"'{decl}' depends on axioms: {AXIOMS}" not in log:
                raise RuntimeError(f"Missing or unexpected axiom report for {decl}")
        if kernel and f"replaying {name}" not in run("leanchecker", "-v", name):
            raise RuntimeError(f"No kernel replay for {name}")


if __name__ == "__main__":
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "4.33.1," not in version:
        raise ValueError("Expected Lean v4.33.1")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="a082871-33-") as directory:
        replay(Path(directory))
