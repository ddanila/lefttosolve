"""Reproduce the external A344728 audit without adding the author's proof to this repo."""

import argparse
from collections import Counter
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = "oeis-a344728"
STATEMENT = f"statements/{ROOT}.lean"
ARCHIVE = "0834a67993c6c94db46b561618772c336284d70d1bdd5f12199d74a87c0837ae"
PUBLIC = "81d85f6a3d80578e33acd8816ec193e44fb196c4df06e0c2e5e0c539988cb94b"
R1 = "86bc9cfc3695070f696c241e5d9671e9ec75714e357cd6e20ed7e0df504d370c"
R2 = "c019397c449085115005b3806b7e63dc935bffd7fc53a3ca36173f3dca250045"
CHECKER = "c604329c2c023ddb0c731e9d35dc5c9a75ab09ca"
STAGED = "2c7b33607497cc84eb9b8fd3cf05b3b197becb0b0f27810d72ca8b59032f08d5"
FIRST = "OMAReductions.R_oeis_a344728_R1"
REDUCTION = "OMAReductions.R_oeis_a344728_R2"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def members(data, size):
    files = {}
    with tarfile.open(fileobj=BytesIO(data), mode="r:xz") as bundle:
        for member in bundle:
            name = member.name
            require(member.isfile() and name not in files, name)
            files[name] = bundle.extractfile(member).read()
    require(len(files) == size, "wrong bundle size")
    return files


def manifest(files):
    lines = files["files.sha256"].decode().splitlines()
    expected = {name: digest(data) for name, data in files.items() if name != "files.sha256"}
    values = {row[66:]: row[:64] for row in lines if row[64:66] == "  "}
    require(values == expected and len(lines) == len(values), "manifest mismatch")


def verdicts(routes):
    """Check that the 13 historical verdicts cover a whole tree on the archived R1."""
    manifest(routes)
    rows = json.loads(routes["accepted-verdicts.json"])
    require({k for k in routes if k.endswith(".lean")} == rows.keys(), "source coverage")
    counts = Counter(row["type"] for row in rows.values())
    require(counts == {"statement": 1, "reduction": 4, "step": 8}, "route counts")
    pending, covered = {ROOT}, []
    for path, row in rows.items():
        name, kind = row["problem"], row["type"]
        directory = {"step": "proofs", "statement": "statements", "reduction": "reductions"}[kind]
        require(path == row["file"] == f"{directory}/{name}.lean", path)
        require(row["checker_commit"] == CHECKER and row["polarity"] == "proof", path)
        require(row["ok"] is True and row["verdict"] == "accepted" and not row["errors"], path)
        require(digest(routes[path]) == row["source_sha256"], path)
        if kind == "statement":
            require(name == ROOT and row["source_sha256"] == PUBLIC, "expanded statement")
            require(not row["dependency_sha256"], path)
            continue
        require(row["log"].rstrip().endswith("depends on axioms: " + AXIOMS), path)
        target = name if kind == "step" else name.rsplit(".R", 1)[0]
        covered.append(target)
        if kind == "reduction":
            count = len(row["hypotheses"])
            require(count >= 2, "empty reduction")
            pending.update(f"{name}.H{j + 1}" for j in range(count))
        chain = [name[:m.start()] for m in re.finditer(r"\.H[1-9]\d*", name)]
        parents = [STATEMENT, *(f"reductions/{ancestor}.lean" for ancestor in chain)]
        deps = {key: digest(routes[key]) for key in parents}
        require(deps == row["dependency_sha256"], f"dependency mismatch for {path}")
        goal = "type_of% @OMA.S_oeis_a344728.main"
        if target != ROOT:
            hypothesis = target.split(".")[-1]
            goal = f'OMA.R_{chain[-1].replace("-", "_").replace(".", "_")}.{hypothesis}'
        require(row["target"] == goal, f"bad target for {path}")
    require(len(covered) == len(pending) and set(covered) == pending, "missing or duplicate step")
    links = sum(len(row["dependency_sha256"]) for row in rows.values())
    require(links == 38, "dependency count")
    print(f"{len(rows)} historical verdicts, {links} dependencies, 4 reductions, 8 terminal proofs")


def audit(data, statement, first, reduction):
    require(digest(data) == ARCHIVE, "unexpected external archive")
    require(digest(statement) == PUBLIC, "unexpected statement")
    require(digest(first) == R1, "unexpected R1")
    require(digest(reduction) == R2, "unexpected R2")
    release = members(data, 10)
    manifest(release)
    routes = members(release["checked-routes.tar.xz"], 15)
    require(routes[STATEMENT] == release[STATEMENT] == statement, "different statement")
    require(routes[f"reductions/{ROOT}.R1.lean"] != first, "historical R1 is now live")
    verdicts(routes)
    modules = members(release["modular-proof.tar.xz"], 438)
    hashes = json.loads(modules["source-manifest.json"])
    order = modules["module-order.txt"].decode().splitlines()
    require(len(hashes) == len(order) == 433, "wrong module count")
    require({m + ".lean" for m in order} == hashes.keys(), "module order mismatch")
    for name, value in hashes.items():
        require(value == digest(modules[name]), name)
    compact = json.loads(release["statement-verdict.json"])
    require(compact["source_sha256"] == digest(modules["Statement.lean"]) != PUBLIC,
            "compact and expanded statement mismatch")
    print("433 module hashes verified, compact and expanded statements distinguished")
    return release, order


def lean_path(folder, module):
    return folder / (module.replace(".", "/") + ".lean")


def original_sources(folder, order):
    records = "".join(f"{digest(lean_path(folder, m).read_bytes())}  {m}\n" for m in order)
    require(digest(records.encode()) == STAGED, "unexpected Lean source or module order")


def stage(release, order, first, reduction, folder):
    """Use only the stage-only path of the pinned, reviewed release script."""
    require(not folder.exists(), "please choose a fresh output directory")
    folder.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        script = base / "rebuild_bundle.py"
        archive = base / "modular-proof.tar.xz"
        expanded = base / "statement.lean"
        for name, path in [(script.name, script), (archive.name, archive), (STATEMENT, expanded)]:
            path.write_bytes(release[name])
        subprocess.run([sys.executable, "-IB", str(script), str(archive), str(folder),
                        "--stage-only", "--statement", str(expanded), "--statement-sha256", PUBLIC],
                       check=True)
    # Removing a definition supplied by the expanded statement leaves an unattached docstring.
    sparse = folder / "SparseEuler.lean"
    source = sparse.read_bytes()
    marker = b"/-- Endpoints of roots"
    require(source.count(marker) == 1, "unexpected comment")
    sparse.write_bytes(source.replace(marker, b"/- Endpoints of roots"))
    staged = (folder / "overlay-order.txt").read_text().splitlines()
    require(staged == ["OMAStatements.S_oeis_a344728", *order, "OfficialTarget"], "staging order")
    original_sources(folder, staged)
    r2 = lean_path(folder, REDUCTION)
    r2.parent.mkdir()
    lean_path(folder, FIRST).write_bytes(first)
    r2.write_bytes(reduction)
    (folder / "Comparison.lean").write_bytes(Path(__file__).with_name("Implication.lean").read_bytes())
    (folder / "order.txt").write_text("\n".join([*staged, FIRST, REDUCTION, "Comparison"]) + "\n")
    print("438 Lean files staged with both current reductions and comparison")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("statement", type=Path)
    parser.add_argument("r1", type=Path)
    parser.add_argument("r2", type=Path)
    parser.add_argument("--stage", type=Path)
    args = parser.parse_args()
    first, reduction = args.r1.read_bytes(), args.r2.read_bytes()
    release, order = audit(args.archive.read_bytes(), args.statement.read_bytes(), first, reduction)
    if args.stage:
        stage(release, order, first, reduction, args.stage)


if __name__ == "__main__":
    main()
