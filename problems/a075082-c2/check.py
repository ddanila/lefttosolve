"""Recheck Palomar's recorded verification and the matched statement offline."""

import argparse
import hashlib
import json
from math import factorial, prod
from pathlib import Path


ENTRY = "PALOMAR-2026-12-21-000040"
PROOF = "0c18f3fc71e73e2b027c76bc0ba819a902fa8b38"
REPORT = "f5ce944a763edd9218a0154ea12cfa2f8684096ae373f2cb3c88c4c40879841e"
TARGET = "c5df000092e9a068125eba8d39252039c9143e3b"
THEOREM = "Erdos373.mem_S_iff"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def compact(source):
    return " ".join(source.split())


def theorem_type(source):
    text = source.split("theorem mem_S_iff (n : ℕ) (l : List ℕ) :", 1)[1]
    return compact(text.split(":=", 1)[0])


def definition(source):
    return compact(source.split("abbrev S : Set (ℕ × List ℕ) :=", 1)[1].split("\n\n", 1)[0])


def pinned(path, digest):
    data = path.read_bytes()
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    assert hashlib.sha1(blob).hexdigest() == digest
    return data.decode()


def table(path, digest):
    data = pinned(path, digest)
    result = "".join(line.split()[2] for line in data.splitlines() if line[:2] in ("%S", "%T", "%U"))
    return list(map(int, result.split(",")))


def check_tables(project):
    smaller = table(project / "A075082.seq", "77eec336436735b20f5474967aed61dc30297b08")
    distinct = table(project / "A058295.seq", "1dfd19c507f8d165601ac2d9e3b9e1016be524eb")
    # Form all products of distinct nonunit factorials up to the last printed term.
    bound = max(smaller[-1], distinct[-1])
    values = {1}
    i = 2
    while (f := factorial(i)) <= bound:
        values |= {v * f for v in values if v * f <= bound}
        i += 1
    assert sorted(x for x in values if x <= distinct[-1]) == distinct
    expected = values - {2} | {10, 16}
    assert sorted(x for x in expected if x <= smaller[-1]) == smaller
    # Compute membership directly for small n without the classification.
    # Descend by the largest selected index. Every recursive branch
    # either has finished or must select another divisor of the quotient.
    def factors(r, top, repeat):
        if r == 1:
            yield ()
        for a in range(2, top + 1):
            q, rem = divmod(r, factorial(a))
            if rem == 0:
                for rest in factors(q, a if repeat else a - 1, repeat):
                    yield (a, *rest)

    gap = [(n, t) for n in range(2, 33) for t in factors(factorial(n), n - 2, True)]
    assert gap == [(9, (7, 3, 3, 2)), (10, (7, 5, 3)), (10, (7, 6)), (16, (14, 5, 2))]
    for n in range(1, 49):
        solutions = list(factors(factorial(n), n - 1, False))
        assert bool(solutions) == (n in expected)
        for t in solutions:
            assert len(t) == len(set(t)) and prod(map(factorial, t)) == factorial(n)
    print("OEIS terms", len(smaller), len(distinct), "products", len(values), "limit", bound)
    print("Repeated indices through 32 and distinct indices through 48 agree.")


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
    assert result["lean_toolchain"] == formal["lean_toolchain"] == "leanprover/lean4:v4.35.0-rc2"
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
    assert meta["source"]["repository"] == "anotb/power-factorials"
    for row in (formal, result["comparator"], json.loads(config)):
        assert row["theorem_names"] == formal["theorem_names"] and THEOREM in row["theorem_names"]
        assert set(row["permitted_axioms"]) == AXIOMS
    challenge = (project / "Challenge.lean").read_text()
    solution = (project / "Solution.lean").read_text()
    statements = pinned(project / "Hickerson/Statements.lean", "a6ed7f46e966673c6121abcbfc118c95b728851a")
    proof = pinned(project / "Hickerson/Classification.lean", "15ea89c72d2c49cf82ba9436b52a9151dfea676d")
    local = Path(__file__).with_name("Implication.lean").read_text()
    arg = local.split("def Classification : Prop :=", 1)[1].split("\n\n", 1)[0]
    assert compact(arg) == "∀ (n : ℕ) (l : List ℕ), " + theorem_type(challenge)
    assert theorem_type(challenge) == theorem_type(solution)
    assert definition(challenge) == definition(statements) == definition(local)
    assert "mem_S_iff_of_cases Hickerson.allCases n l" in solution
    assert "theorem allCases :" in proof and "bySize pair" in proof
    assert "type_of% @OMA.S_oeis_a075082_c2.main" in local
    print(ENTRY, "v1", result["status"], THEOREM)
    print("Both kernels accepted. The membership types and solution sets agree.")
    check_tables(project)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("entry", "report", "project", "statement"):
        cli.add_argument(name, type=Path)
    check(**vars(cli.parse_args()))
