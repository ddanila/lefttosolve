#!/usr/bin/env python3
"""Assemble the four-obligation reduction for the finite A334052 certificate."""

from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    original = "A334052Finite"
    namespace = "OMA.R_oeis_a334052_R1_H1_R1"
    prefix = (directory / "certificate-prefix.lean.in").read_text()
    prefix = prefix.removesuffix(f"end {original}\n")
    prefix = prefix.replace(f"namespace {original}\n", f"namespace {namespace}\n", 1)
    data = subprocess.check_output(
        [sys.executable, str(directory / "pack_offsets.py"), *sys.argv[1:]], text=True
    )
    suffix = (directory / "reduction-suffix.lean.in").read_text()
    print(prefix + data + suffix, end="")


if __name__ == "__main__":
    main()
