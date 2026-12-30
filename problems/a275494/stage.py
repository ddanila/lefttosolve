#!/usr/bin/env python3
"""Stage unedited inputs for replay of the primitive weird number comparisons."""

import argparse
import hashlib
from pathlib import Path

UPSTREAM = "78200143bb8699ca0e429bc10816680c728a3820"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROOF = "proofs/Erdos470.erdos_470.parts.ii.lean"
PROOF_BLOB = "a1a0ae5cc2112c4ba3c6094a10d250376a2dd71b"
CATALOG = "FormalConjectures/ErdosProblems/470.lean"
CATALOG_BLOB = "e6e17a2a031ec804a1107a024e1fc3eac9a75130"
STATEMENTS = {
    "a275491": "b095232fffbe4e6fc217ae568be8d7f8d4693d54",
    "a275492": "69ceb9f6fd1451f9e395b06564be08e371dbcf60",
    "a275493": "d963ccb7f15a403117e31820dcfdbb44e59436ee",
    "a275494": "5c0a780295032bff3ae63da86f47294a8ad31204",
}


def pinned(path: Path, blob: str) -> bytes:
    data = path.read_bytes()
    digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if digest != blob:
        raise ValueError(f"{path} expected {blob}, got {digest}")
    return data


def stage(upstream: Path, catalog: Path, dest: Path, target: str = "a275494") -> None:
    blob = STATEMENTS[target]
    problem = Path(__file__).resolve().parent.parent / target
    inputs = {
        CATALOG: pinned(catalog / CATALOG, CATALOG_BLOB),
        "Assembled.lean": pinned(upstream / PROOF, PROOF_BLOB),
    }
    name = f"OMAStatements/S_oeis_{target}.lean"
    inputs[name] = pinned(upstream / f"statements/oeis-{target}.lean", blob)
    for name in ("Implication.lean", "Compose.lean"):
        inputs[name] = (problem / name).read_bytes()
    dest.mkdir(parents=True, exist_ok=False)
    for name, source in inputs.items():
        path = dest / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source)
        print(name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help=f"open-math-agents at {UPSTREAM}")
    parser.add_argument("catalog", type=Path, help=f"formal-conjectures at {FORMAL_CONJECTURES}")
    parser.add_argument("dest", type=Path, help="new directory for the Lean modules")
    parser.add_argument("--target", choices=sorted(STATEMENTS), default="a275494")
    args = parser.parse_args()
    stage(args.upstream, args.catalog, args.dest, args.target)
