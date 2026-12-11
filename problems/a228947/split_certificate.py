"""Split a generated Lean certificate into independently checked modules."""

import argparse
import re
from pathlib import Path


def split_certificate(source, destination, group_size):
    certificate = (
        source.read_text()
        .replace("private def ", "def ")
        .replace("private theorem ", "theorem ")
    )
    starts = list(re.finditer(r"^def steps(\d+) :", certificate, re.MULTILINE))
    if not starts:
        raise ValueError("certificate contains no replay chunks")
    suffix_start = certificate.index("\ndef suffix") + 1
    header = certificate[: certificate.index("def boxes0")]
    modules = []
    destination.mkdir(parents=True, exist_ok=True)
    for index in range(0, len(starts), group_size):
        last = index + group_size
        end = starts[last].start() if last < len(starts) else suffix_start
        block = certificate[starts[index].start() : end]
        state_start = certificate.index(f"def boxes{index} :")
        state_end_marker = "def steps0" if index == 0 else f"theorem checked{index - 1}"
        state_end = certificate.index(state_end_marker, state_start)
        state = certificate[state_start:state_end].replace(
            f"def boxes{index} :", f"def groupStart{index} :"
        )
        block = block.replace(
            f"steps{index} boxes{index} ", f"steps{index} groupStart{index} "
        )
        module = f"FourPrimeGroup{index:04d}"
        (destination / f"{module}.lean").write_text(header + state + block)
        modules.append(module)
    imports = "".join(f"import {module}\n" for module in modules)
    final = certificate[suffix_start:].replace("suffix0 boxes0", "suffix0 groupStart0")
    (destination / "FourPrime.lean").write_text(
        imports + header.split("\n", 1)[1] + final
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--group-size", type=int, default=4)
    arguments = parser.parse_args()
    if arguments.group_size < 1:
        parser.error("--group-size must be positive")
    split_certificate(arguments.source, arguments.destination, arguments.group_size)
