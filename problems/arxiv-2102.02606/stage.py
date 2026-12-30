#!/usr/bin/env python3
"""Stage five pinned files from an upstream checkout for the conditional replay."""
from pathlib import Path
import argparse
import subprocess

TARGET = "arxiv-2102.02606"
PIN = "0073bb7f4af8d06a9e847b12d984049b02627e65"
INPUTS = [
    (f"statements/{TARGET}.lean", "de04c4bdd0c1ef4c1551ba1a4a933dba2f3226ea",
     "OMAStatements/S_arxiv_2102_02606"),
    (f"reductions/{TARGET}.R1.lean", "70144de45203f8f5d151f580d41711a6787526dc",
     "OMAReductions/R_arxiv_2102_02606_R1"),
    (f"proofs/{TARGET}.R1.H1.lean", "4255c58c35f42b7d3f52240791bbc6e57e09f5b7", "Part1"),
    (f"proofs/{TARGET}.R1.H2.lean", "846c239aff4f8a7d0f08c28b0b8d173577ddb05c", "Part2"),
    (f"proofs/{TARGET}.R1.H3.lean", "7c430785d6ab2a82d4cd42dc9e9521b0a67049ac", "Part3"),
]


def stage(root: Path, dest: Path):
    """Use only the five checked source files. Change only the three exported names."""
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
    (dest / "Implication.lean").write_bytes(
        Path(__file__).with_name("Implication.lean").read_bytes()
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help=f"upstream checkout at {PIN}")
    parser.add_argument("dest", type=Path, help="new directory for the Lean modules")
    args = parser.parse_args()
    stage(args.upstream, args.dest)
