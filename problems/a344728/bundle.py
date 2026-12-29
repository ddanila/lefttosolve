"""Build a local test file for the author of the modular proof. Does not publish it."""

import argparse
from pathlib import Path
import re

from replay import REDUCTION, R2, digest, lean_path, original_sources, require

HEADER = """import {module}
import Mathlib

-- Credit: Robert Leshner, original all-orientations proof and Lean modules.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/98445
-- Source: https://github.com/rleshner/open-math-agents/commit/3b3c2f1060379b1bf8439fe37c55f533e1442cc6
-- The local replay packages the modules and scopes the options one theorem at a time.
"""


def section(name, body):
    """Preserve the order of the library, resetting local notation and opens at each boundary."""
    if name == "MomentAlgebra":
        # These four private lemmas are identical to four in TotalAlgebra.
        body = re.sub(r"\b(xz|rb|rc|bc)\b", r"moment_\1", body)
    declarations = []
    opts = []
    for line in body.splitlines():
        if line.startswith(("import ", "#print axioms ", "set_option linter.unusedSimpArgs ")):
            continue
        if re.fullmatch(r"set_option (maxRecDepth|maxHeartbeats) \d+", line):
            opts.append(line + " in")
            continue
        if opts and re.match(r"^(?:private )?(?:theorem|lemma) ", line):
            declarations.extend(opts)
        declarations.append(line)
    return "\nsection\n" + "\n".join(declarations).strip() + "\nend\n"


def conclusion(folder, root):
    if root:
        official = lean_path(folder, "OfficialTarget").read_text()
        return "\n" + official[official.index("theorem OMA.solution"):].split("#print")[0].strip() + "\n"
    bridge = Path(__file__).with_name("Implication.lean").read_text()
    start = bridge.index("theorem polynomial")
    end = bridge.index("/--", start)
    transfer = bridge[start:end].replace("theorem allTrue", "theorem OMA.solution")
    transfer = transfer.replace("OMA.solution f hf", "TypeDTilting.Chapoton.all_orientations hf")
    transfer = transfer.replace("dsimp only at hc", "unfold TypeDTilting.Chapoton.result at hc")
    return ("\n-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397835\n"
            "-- The natural-number specialization uses the statement by @kkvirani.\n"
            "open TypeDTilting.Cross\n\n" + transfer.rstrip() + "\n")


def make(folder, root=False):
    order = (folder / "overlay-order.txt").read_text().splitlines()
    original_sources(folder, order)
    require(digest(lean_path(folder, REDUCTION).read_bytes()) == R2, "wrong reduction")
    result = [HEADER.format(module=order[0] if root else REDUCTION)]
    for name in order[1:-1]:
        body = lean_path(folder, name).read_text()
        if name != "KernelAudit":
            result.append(section(name, body))
    result.append(conclusion(folder, root))
    return "".join(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--root", action="store_true", help="target the original problem instead of R2.H2")
    args = parser.parse_args()
    code = make(args.folder, args.root).encode()
    require(len(code) <= 1850 * 1024, "over the current limit")
    with args.output.open("xb") as file:
        file.write(code)
    print("Local test file", len(code), "bytes", digest(code))
