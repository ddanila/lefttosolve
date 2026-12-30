"""Recheck Palomar's recorded verification and the matched statement offline."""

import argparse
import hashlib
import json
from pathlib import Path


ENTRY = "PALOMAR-2026-12-25-000167"
PROOF = "1927e00ddc59c199d6968d699b3ab8f20c5e8296"
REPORT = "9eae518d5a53595eccbc8233327934ed35651eb6f6a6fdfd6de04523f0437a42"
TARGET = "f3771bfda587f18961e4aa95a0ff1469e4ef06f8"
THEOREM = "mandelbrot_locallyConnected"
THEOREMS = [THEOREM, THEOREM + "_metric"]
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def compact(source):
    return " ".join(source.split())


def theorem_type(source):
    text = source.split("theorem " + THEOREM + " : ", 1)[1]
    return compact(text.split(":=", 1)[0])


PAPERS = {
    "work.pdf": "237e13ef6da21afbb913074e31b992cb54f101878caaada2fb457ccb19cd9749",
    "sch.pdf": "2ad1d8850bbf6c4ed9ae6e7f292479de71e26a4eb77c3628fd36caf151f151ae",
    "mcm.pdf": "27b96854154af36096a667cb7406c5196f8bbbd3e6c9fc310dc653a10c50bd52",
}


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
    assert result["lean_toolchain"] == formal["lean_toolchain"] == "leanprover/lean4:v4.36.0"
    assert result["challenge"]["untrusted_sources"] == []
    assert result["challenge"]["trust_level"] == "high"
    checks = result["kernel_attempts"]
    assert {k["name"] for k in checks} == {"con-ron", "nanoda"}
    assert all(k["status"] == "accepted" and k["exit_code"] == 0 for k in checks)
    for name in ("challenge", "solution"):
        path = result[name]["path"]
        assert path == formal[name + "_path"] == "lean/" + name.title() + ".lean"
        assert sha256((project / path).read_bytes()) == result[name]["sha256"] == verify[name + "_sha256"]
    config = (project / "lean/comparator.json").read_bytes()
    assert sha256(config) == result["comparator"]["sha256"]
    for row in (formal, result["comparator"], json.loads(config)):
        assert row["theorem_names"] == THEOREMS
        assert set(row["permitted_axioms"]) == AXIOMS
    challenge = (project / "lean/Challenge.lean").read_text()
    solution = (project / "lean/Solution.lean").read_text()
    local = Path(__file__).with_name("Implication.lean").read_text()
    arg = local.split("theorem transfer", 1)[1].split("(h : ", 1)[1].split(")\n    (hint :", 1)[0]
    assert theorem_type(challenge) == theorem_type(solution) == compact(arg)
    assert "MLC.mlc_unconditional" in solution
    for name, digest in PAPERS.items():
        assert sha256(entry.with_name(name).read_bytes()) == digest, name
    print(ENTRY, "v1", result["status"], THEOREM)
    print("Both kernels accepted. The topological theorem types agree.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("entry", "report", "project", "statement"):
        cli.add_argument(name, type=Path)
    check(**vars(cli.parse_args()))
