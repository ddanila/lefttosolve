"""Match two verified Surányi statements and recheck the first sequence values."""

import hashlib
import json
from math import factorial
from pathlib import Path
import sys


THEOREM = "Erdos373.erdos_373.variants.suranyi"
PROJECTS = {
    "mahajan": (
        "PALOMAR-2026-12-19-000145", "Siddhartha-Mahajan/suranyi-lean",
        "4bed305bd6c6483ccb9302893305b21e50e759c0",
        "82492da03c5c305def1f962ace3d94ede3a73797c3c4302f4e0b97a4fe8ae7ab",
        "have hsol := Suranyi.suranyi_complete",
    ),
    "banthia": (
        "PALOMAR-2026-12-21-000040", "anotb/power-factorials",
        "0c18f3fc71e73e2b027c76bc0ba819a902fa8b38",
        "f5ce944a763edd9218a0154ea12cfa2f8684096ae373f2cb3c88c4c40879841e",
        "erdos_373.variants.suranyi_of_cases Hickerson.allCases",
    ),
}
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def compact(source):
    return " ".join(source.split())


def theorem_type(source):
    text = source.split("theorem erdos_373.variants.suranyi :", 1)[1]
    return compact(text.split(":=", 1)[0])


def pinned(path, digest):
    data = path.read_bytes()
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    assert hashlib.sha1(blob).hexdigest() == digest
    return data.decode()


def table(path, digest):
    data = pinned(path, digest)
    result = "".join(line.split()[2] for line in data.splitlines() if line[:2] in ("%S", "%T", "%U"))
    return list(map(int, result.split(",")))


def verify(project, expected):
    ident, repo, commit, digest, witness = PROJECTS[project.name]
    meta = json.loads((project / "entry").read_bytes())
    raw = (project / "mechanical-report.json").read_bytes()
    assert (meta["id"], meta["version"], meta["status"]) == (ident, 1, "registered")
    verify, formal = meta["verification"], meta["formalization"]
    assert sha256(raw) == digest == verify["mechanical_report_sha256"]
    result = json.loads(raw)
    assert result["status"] == "pass" and result["errors"] == result["warnings"] == []
    assert result["checked_at"] == verify["verified_at"]
    assert result["workflow_url"] == verify["workflow_url"]
    assert result["source"]["commit"] == commit == meta["source"]["commit"]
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
    assert meta["source"]["repository"] == repo
    for row in (formal, result["comparator"], json.loads(config)):
        assert row["theorem_names"] == formal["theorem_names"] and THEOREM in row["theorem_names"]
        assert set(row["permitted_axioms"]) == AXIOMS
    challenge = (project / "Challenge.lean").read_text()
    solution = (project / "Solution.lean").read_text()
    assert theorem_type(challenge) == theorem_type(solution) == compact(expected)
    assert witness in solution
    print(ident, "v1", "two accepted kernels", THEOREM)


def enumerate_pairs(limit):
    fac = [1]
    for i in range(1, limit + 1):
        fac.append(i * fac[-1])
    indices = {n: i for i, n in enumerate(fac) if i >= 2}
    for n in range(3, limit + 1):
        # If b <= a < n, the quotient n!/a! strictly increases as a
        # decreases, whereas the upper bound a! strictly decreases.
        quotient = 1
        for a in range(n - 1, 1, -1):
            quotient *= a + 1
            if quotient > fac[a]:
                break
            if quotient in indices:
                yield n, a, indices[quotient]


def check(root):
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    pinned(root / "live.lean", "d10e487d106ca99359e410436ca5e9049e5da9b2")
    local = Path(__file__).with_name("Implication.lean").read_text()
    expected = local.split("def Suranyi : Prop :=", 1)[1].split("\n\n", 1)[0]
    assert "type_of% @OMA.S_oeis_a109095.main" in local
    for name in PROJECTS:
        verify(root / name, expected)
    data = table(root / "A109095.seq", "5dd0c1634147e23312711f5cb07678dcb5e5a395")
    assert data == sorted([10] + [factorial(i) for i in range(3, 24)])
    assert list(enumerate_pairs(1024)) == [(6, 5, 3), (10, 7, 6), (24, 23, 4), (120, 119, 5), (720, 719, 6)]
    print(len(data), "listed terms and all factorizations through 1024 agree.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
