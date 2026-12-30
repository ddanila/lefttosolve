"""Recheck Palomar's recorded verification and the matched statement offline."""

import argparse
import hashlib
import json
from pathlib import Path


ENTRY = "PALOMAR-2026-12-23-000024"
PROOF = "367386c9e37a50334d516d6854c715747e1794d4"
REPORT = "10f43766bd1a90cc9d95e58a4b6818f913fd61b8a68a13ad9e01eeb471bb26c0"
TARGET = "dcc5197a13ebe3354a12264dea639596b6aa74da"
THEOREM = "GorensteinSymmetry.Challenge.allFieldsRefutation"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def compact(source):
    return " ".join(source.split())


def definitions(source):
    """Compare the two declarations literally after setting the universe to 0."""
    start = source.index("def HasCounterexample ")
    middle = source.index("def AllFieldsRefutation ", start)
    first = source[start:middle].split("/--")[0]
    second = source[middle:].split("\n\n")[0]
    return compact(first + "\n" + second).replace("Type u", "Type")


def check(entry, report, project, statement):
    if not __debug__:
        raise RuntimeError("Run the verifier without the Python optimization flag")
    meta = json.loads(entry.read_bytes())
    raw = report.read_bytes()
    target = statement.read_bytes()
    blob = b"blob " + str(len(target)).encode() + b"\0" + target
    assert hashlib.sha1(blob).hexdigest() == TARGET
    assert (meta["id"], meta["version"], meta["status"]) == (ENTRY, 1, "registered")
    verify, formal = meta["verification"], meta["formalization"]
    assert sha256(raw) == REPORT == verify["mechanical_report_sha256"]
    result = json.loads(raw)
    assert result["status"] == "pass" and result["errors"] == result["warnings"] == []
    assert result["checked_at"] == verify["verified_at"]
    assert result["workflow_url"] == verify["workflow_url"]
    assert result["source"]["commit"] == PROOF == meta["source"]["commit"]
    assert result["lean_toolchain"] == formal["lean_toolchain"] == "leanprover/lean4:v4.37.0-rc1"
    assert result["challenge"]["untrusted_sources"] == []
    assert result["challenge"]["trust_level"] == "high"
    checks = result["kernel_attempts"]
    assert {k["name"] for k in checks} == {"con-ron", "nanoda"}
    assert all(k["status"] == "accepted" and k["exit_code"] == 0 for k in checks)
    for name in ("challenge", "solution"):
        path = result[name]["path"]
        assert path == formal[name + "_path"] == name.title() + ".lean"
        assert sha256((project / path).read_bytes()) == result[name]["sha256"] == verify[name + "_sha256"]
    config = (project / "comparator.json").read_bytes()
    assert sha256(config) == result["comparator"]["sha256"]
    for row in (formal, result["comparator"], json.loads(config)):
        assert row["theorem_names"] == [THEOREM]
        assert set(row["permitted_axioms"]) == AXIOMS
    external = (project / "Challenge.lean").read_text()
    internal = (project / "GorensteinSymmetry/Statement.lean").read_text()
    local = Path(__file__).with_name("Implication.lean").read_text()
    assert definitions(external) == definitions(internal) == definitions(local)
    assert "theorem " + THEOREM in external
    assert "theorem " + THEOREM in (project / "Solution.lean").read_text()
    print(ENTRY, "v1", result["status"], THEOREM)
    print("Both kernels accepted. The specialized field and module declarations agree.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("entry", "report", "project", "statement"):
        cli.add_argument(name, type=Path)
    check(**vars(cli.parse_args()))
