"""Audit regression checks. Supply the original archive and upstream files as for replay.py."""

import argparse
import contextlib
import io
import json
from pathlib import Path
import tempfile

import bundle
import examples
import replay


def expect_error(label, function, *args):
    try:
        function(*args)
    except ValueError:
        print("rejected", label)
    else:
        raise AssertionError(f"accepted {label}")


def check_verdict(release, name, change):
    """Update the outer manifest too, to exercise the internal checks."""
    files = replay.members(release["checked-routes.tar.xz"], 15)
    rows = json.loads(files["accepted-verdicts.json"])
    step = next(k for k in rows if k.startswith("proofs/"))
    change(rows, step)
    files["accepted-verdicts.json"] = json.dumps(rows).encode()
    files["files.sha256"] = "".join(
        f"{replay.digest(v)}  {k}\n" for k, v in files.items() if k != "files.sha256"
    ).encode()
    replay.manifest(files)
    expect_error(name, replay.verdicts, files)


def run(archive, statement, r1, r2):
    release, order = replay.audit(archive, statement, r1, r2)
    expect_error("changed archive", replay.audit, archive[:-1], statement, r1, r2)
    expect_error("changed statement", replay.audit, archive, statement + b" ", r1, r2)
    routes = replay.members(release["checked-routes.tar.xz"], 15)
    old = routes[f"reductions/{replay.ROOT}.R1.lean"]
    expect_error("obsolete route", replay.audit, archive, statement, old, r2)
    expect_error("changed R2", replay.audit, archive, statement, r1, r2 + b" ")
    check_verdict(release, "missing verdict", lambda rows, k: rows.pop(k))
    check_verdict(release, "unsuccessful verdict", lambda rows, k: rows[k].update(ok=False))
    check_verdict(release, "missing dependency", lambda rows, k: rows[k]["dependency_sha256"].popitem())
    check_verdict(release, "other goal", lambda rows, k: rows[k].update(target="True"))
    check_verdict(release, "other source", lambda rows, k: rows[k].update(source_sha256=replay.PUBLIC))
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "build"
        replay.stage(release, order, r1, r2, folder)
        expect_error("reuse of stage", replay.stage, release, order, r1, r2, folder)
        sequence = (folder / "order.txt").read_text().splitlines()
        replay.require(len(sequence) == len(set(sequence)) == 438, "incomplete replay")
        replay.require(all(replay.lean_path(folder, k).is_file() for k in sequence), "missing file")
        expect_error("reordered modules", replay.original_sources, folder, reversed(sequence[:-3]))
        root = bundle.make(folder, True)
        step = bundle.make(folder)
        replay.require(root.startswith("import OMAStatements.S_oeis_a344728\n"), "statement import")
        replay.require(step.startswith("import OMAReductions.R_oeis_a344728_R2\n"), "reduction import")
        replay.require("theorem OMA.solution : type_of% @OMA.S_oeis_a344728.main" in root, "root type")
        replay.require("theorem OMA.solution : OMA.R_oeis_a344728_R2.H2" in step, "step type")
        for code, expected in (
            (root, "a2db9b9c8dcb1d7b143bc988faab6e43d8e51712767c308df4fc79218510fe8f"),
            (step, "3e8046d7730b3497fdbf57f57d56b77263f09997d12b212d5e37066da75301af"),
        ):
            replay.require(code.count("theorem OMA.solution") == 1, "wrong final theorem count")
            replay.require(len(code.encode()) <= 1850 * 1024, "over the current limit")
            replay.require(replay.digest(code.encode()) == expected, "different local bundle")
            print("local bundle", len(code.encode()), replay.digest(code.encode()))
        table = folder / "CertificateTable.lean"
        text = table.read_text()
        with contextlib.redirect_stdout(io.StringIO()):
            examples.check_table(text)
        expect_error("omitted default", examples.check_table, text.replace("| _, _, _ => 0", ""))
        tampered = text.replace("18446752869806768130", "0", 1)
        replay.require(tampered != text, "unexpected first word")
        expect_error("broken first witness", examples.check_table, tampered)
        table.write_text(tampered)
        expect_error("changed staged proof", bundle.make, folder, True)
    print("A344728 regression checks passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("statement", type=Path)
    parser.add_argument("r1", type=Path)
    parser.add_argument("r2", type=Path)
    args = parser.parse_args()
    run(args.archive.read_bytes(), args.statement.read_bytes(), args.r1.read_bytes(), args.r2.read_bytes())
