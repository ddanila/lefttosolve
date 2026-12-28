"""Compare @wzwzwz9394's pinned semiperimeter release with two OMA statements.

Read-only consistency check. Does not execute repository code, check proof
terms or establish that a declaration table was produced by Lean.
"""

import gzip
import hashlib
import re
import sys
from pathlib import Path


MANIFEST = "1bf19059856c58d3d18c3a10ef8e3da9e507ae835e9697d5d70e021f3e1d7728"
TARGETS = {
    "A385812": ("149db31788a69d13351738332df895b54168c3fb", "A385812", 260690),
    "A386525": ("ab656bac615439b39af6b2dffb636ecdef36f6a9", "Bridge", 260652),
}
BASE = "A385812.Specification"
BOUND = "AffineGRH.New.Reduction.OneSidedBound"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(ok, label):
    if not ok:
        raise ValueError(f"mismatch in {label}")


def check_files(project, dep):
    sums = (project / "SHA256SUMS").read_bytes()
    require(hashlib.sha256(sums).hexdigest() == MANIFEST, "pinned manifest")
    for line in sums.decode().splitlines():
        expected, path = line.split("  ", 1)
        require(hashlib.sha256((project / path).read_bytes()).hexdigest() == expected, path)

    lines = (project / "verification/modules.tsv").read_text().splitlines()
    hashes = dict(row.split("\t") for row in lines[1:])
    sources = {}
    for mod in (BASE, "A385812.Elementary", "A385812.Transfer", "A385812",
                "Audit437", "Bridge", "ElliottSolution", BOUND):
        root = dep if mod in ("ElliottSolution", BOUND) else project
        data = (root / (mod.replace(".", "/") + ".lean")).read_bytes()
        require(hashlib.sha256(data).hexdigest() == hashes[mod], mod)
        # These particular files use simple, non-nested block comments here.
        sources[mod] = " ".join(re.sub(r"/-.*?-/", "", data.decode(), flags=re.S).split())
    require("theorem grh : DirichletLNonvanishingRightOfHalf := by" in sources[BOUND], BOUND)
    require("separate_observations New.grh ha hM hα hu hδ" in sources["ElliottSolution"],
            "Elliott uniformity")
    print(f"{len(sums.splitlines())} manifest entries and {len(sources)} module hashes match")
    return sources


def check_target(verification, oma, name, oid, proof, sources):
    slug = "oeis-" + name.lower()
    data = (oma / "statements" / (slug + ".lean")).read_bytes()
    git_blob = b"blob %d\0" % len(data) + data
    require(hashlib.sha1(git_blob).hexdigest() == oid, slug)
    require(data == (verification / "targets" / (name + ".lean.txt")).read_bytes(), name)
    target = " ".join(re.sub(r"/-.*?-/", "", data.decode(), flags=re.S).split())
    ns = "OMA.S_" + slug.replace("-", "_")
    defs, rest = target.split("namespace " + ns + " ")[1].split(" theorem main : ")
    goal, end = rest.split(" := by sorry end ")
    require(end == ns, ns)
    decl = sources[BASE if name == "A385812" else proof]
    require("namespace " + ns + " " + defs + " " in decl, name + " definitions")
    require("def Statement : Prop := " + goal + " " in decl, name + " Statement")
    body = ("LR.of_separate LR.product_law" if name == "A385812" else
            "by exact runs_iff_blocks.mpr blocks")
    require(f"theorem main : {goal} := {body} end {ns}" in sources[proof], ns + ".main")
    return ns


def check_trace(folder, ns, module, count):
    data = gzip.decompress((folder / "declarations.tsv.gz").read_bytes())
    checksum = (folder / "declarations.sha256").read_text().split()[0]
    require(hashlib.sha256(data).hexdigest() == checksum, ns + " trace")
    rows = data.decode().splitlines()
    names = dict(row.split("\t") for row in rows)
    require(len(names) == len(rows) == count, ns + " declaration count")
    require("sorryAx" not in names and "OMA.solution" not in names, ns + " exclusions")
    main = ns + ".main"
    for decl, mod in [(main, module), ("LR.runs", "A385812.Elementary"),
                      ("New.grh", BOUND), ("AffineElliott.Registration.separate", "ElliottSolution"),
                      ("propext", "Init.Core"), ("Classical.choice", "Init.Prelude"),
                      ("Quot.sound", "Init.Prelude")]:
        require(names.get(decl) == mod, decl)
    audit = (folder / "inspection.txt").read_text().splitlines()
    require(audit[0] == "root " + main and audit[1].startswith(f"visited {count} kernel ")
            and audit[2:4] == ["unsafe declarations 0", "axioms #" + AXIOMS], main)
    for line in audit[4:]:
        kind, decl = line.split()
        require(kind in ("uses", "excludes") and (decl in names) == (kind == "uses"), line)
    axioms = (folder / "axioms.txt").read_text().splitlines()
    suffix = " depends on axioms: " + AXIOMS
    require(f"'{main}'" + suffix in axioms and all(s.endswith(suffix) for s in axioms), main)
    print(f"{main} matches the site target and {count} distinct declaration rows")


def main(project, oma, dep):
    sources = check_files(project, dep)
    verification = project / "verification"
    for name, (oid, proof, count) in TARGETS.items():
        ns = check_target(verification, oma, name, oid, proof, sources)
        check_trace(verification / name, ns, proof, count)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: check_release.py SEMIPERIMETER_DIR OMA_DIR AFFINE_ELLIOTT_DIR")
    main(*map(Path, sys.argv[1:]))
