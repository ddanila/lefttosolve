#!/usr/bin/env python3
"""Stage eight pinned files from an upstream checkout for the equal-gap replay."""
from pathlib import Path
import argparse
import subprocess

TARGET = "oeis-a062730"
PIN = "7b9ba4779be0aa3b3f6973774eaacc742f3f4f23"
INPUTS = [
    (f"statements/{TARGET}.lean", "c1095eaed5d2ceabcdce2c2e65d9948a94d30125",
     "OMAStatements/S_oeis_a062730"),
    (f"reductions/{TARGET}.R2.lean", "b23b412b9dc898cf8e257ffa6409034027bb4fce",
     "OMAReductions/R_oeis_a062730_R2"),
    (f"reductions/{TARGET}.R3.lean", "4665354b95a24e18c7c1950f7ce4abc3e5e7fc92",
     "OMAReductions/R_oeis_a062730_R3"),
    (f"reductions/{TARGET}.R2.H1.R2.lean", "22b2398e47dd5ed46edd1751b128d44ad76f9b81",
     "OMAReductions/R_oeis_a062730_R2_H1_R2"),
    (f"proofs/{TARGET}.R2.H1.R2.H1.lean", "9456c8ef5c41b4d976e9a78811446d3abec4ae35", "Part1"),
    (f"proofs/{TARGET}.R2.H1.R2.H2.lean", "c3ca11d5004676ec04575a168027f81979b8f23a", "Part2"),
    (f"proofs/{TARGET}.R2.H1.R2.H3.lean", "bbf86b804aafbfa2f30e82c05cc60892990075c8", "Part3"),
    (f"proofs/{TARGET}.R2.H1.R2.H4.lean", "c649f7a59e07ca99bb3499334e444568c42ef222", "Part4"),
]


def stage(root: Path, dest: Path):
    """Use only the eight checked source files. Change only the four exported names."""
    ready = {}
    for rel, expected, module in INPUTS:
        source = (root / rel).read_bytes()
        digest = subprocess.check_output(
            ["git", "hash-object", "--stdin"], input=source, text=False
        ).decode().strip()
        if digest != expected:
            raise ValueError(f"{rel} differs from upstream commit {PIN}")
        if module.startswith("Part"):
            needle = b"theorem OMA.solution :"
            if source.count(needle) != 1 or source.count(b"OMA.solution") != 1:
                raise ValueError(f"ambiguous declaration in {rel}")
            new = f"theorem OMA.solutionH{module[-1]} :".encode()
            source = source.replace(needle, new)
        ready[module + ".lean"] = source
    dest.mkdir(parents=True, exist_ok=False)
    for name, content in ready.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        print(name)
    for name in ("Implication.lean", "Compose.lean"):
        (dest / name).write_bytes(Path(__file__).with_name(name).read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help=f"upstream checkout at {PIN}")
    parser.add_argument("dest", type=Path, help="new directory for the Lean modules")
    args = parser.parse_args()
    stage(args.upstream, args.dest)
