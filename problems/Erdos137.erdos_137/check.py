"""Replay the source checks and stage the exact OMA modules in a clean directory."""

import hashlib
import re
import sys
import tarfile
from pathlib import Path

MANIFEST = "1b08ccb60dd46c102215b77c29d714ab9ac2bf6c55b16d4e19220dbc0280ac8d"
FILES = {
    "proofs/Erdos137.erdos_137.R1.H1.R1.H1.R1.H2.lean": "e4837349d3bceb59c8fc2fc9c2153201b8d6be16",
    "proofs/Erdos137.erdos_137.R1.H1.R1.H2.lean": "d8ce14dd0f16ffe89b19f0575b45e53087f9bcbf",
    "proofs/Erdos137.erdos_137.R1.H1.R2.H2.lean": "e2a7650a3c89e03309047936618f3ec8b4215d54",
    "proofs/Erdos137.erdos_137.R1.H2.R1.H1.R1.H2.lean": "fea9b3fb5f7f4bb5cc07d67b42a13fb9b9bf81ff",
    "proofs/Erdos137.erdos_137.R1.H2.R1.H2.lean": "a4f2ae0ed0be98b710ac6a69c67cd9970a69c5a4",
    "proofs/Erdos137.erdos_137.R1.H2.R2.H1.R1.H2.lean": "46767038e8414f9a9573948f2bb67ecc33e49023",
    "proofs/Erdos137.erdos_137.R1.H2.R2.H2.lean": "e04f02603d4784a423bbf088e3194c8b92179e61",
    "reductions/Erdos137.erdos_137.R1.H1.R1.H1.R1.lean": "a8db96cd1285a7b3422e84bdb3788f744afd0f82",
    "reductions/Erdos137.erdos_137.R1.H1.R1.lean": "bba1988318b4cdec446b3d5ec731e1574f30cf80",
    "reductions/Erdos137.erdos_137.R1.H1.R2.lean": "6b39b337b889d52dd0a2e73500bbeae20e4fdf23",
    "reductions/Erdos137.erdos_137.R1.H2.R1.H1.R1.lean": "65c64c4d799e5e7632454ca2fcee16ac92724659",
    "reductions/Erdos137.erdos_137.R1.H2.R1.lean": "f3117f57359cfe4cccd3c812f6c7f8895404f6b4",
    "reductions/Erdos137.erdos_137.R1.H2.R2.H1.R1.lean": "f602cdf11f31f4c222cfd5dc84b1b816cac295e3",
    "reductions/Erdos137.erdos_137.R1.H2.R2.lean": "404606069c4c7f916a922d01df8bd4a9c6e9f09b",
    "reductions/Erdos137.erdos_137.R1.lean": "a2366ddb37366e88f5b4328f820a2845b15170bb"
}


def verify_archive(archive):
    hashes, deps = {}, {}
    with tarfile.open(archive, "r|gz") as source:
        for entry in source:
            if "/Lean/" not in entry.name or not entry.isfile():
                continue
            path = entry.name.split("/Lean/", 1)[1]
            assert path not in hashes
            data = source.extractfile(entry).read()
            hashes[path] = hashlib.sha256(data).hexdigest()
            if path == "SHA256SUMS":
                assert hashes[path] == MANIFEST
                want = {row[66:]: row[:64] for row in data.decode().splitlines()}
            if path.startswith("src/") and path.endswith(".lean"):
                name = path[4:-5].replace("/", ".")
                assert name not in deps
                deps[name] = set(re.findall(
                    r"^(?:public\s+|private\s+|meta\s+)*import +(?:all +)?([^\s]+)",
                    data.decode(), re.MULTILINE,
                ))
    assert hashes.pop("SHA256SUMS") == MANIFEST
    assert len(want) == 3577 and hashes == want
    seen, todo = set(), ["UpFinalSolution"]
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        todo.extend(deps[key].intersection(deps))
    edges = sum(len(deps[key].intersection(seen)) for key in seen)
    assert seen == deps.keys() and len(seen) == 3564 and edges == 6616
    print(f"{len(want)} files matched, {len(seen)} modules and {edges} local imports")


def stage(oma):
    for directory in ("OMAReductions", "Proofs"):
        Path(directory).mkdir()
    files = []
    for path in sorted(FILES, key=lambda x: (not x.startswith("reductions/"), x.count("."), x)):
        data = (oma / path).read_bytes()
        blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        assert blob == FILES[path], path
        name = Path(path).stem.replace(".", "_")
        if path.startswith("reductions/"):
            out = Path("OMAReductions") / f"R_{name}.lean"
        else:
            assert data.count(b"theorem OMA.solution") == 1
            data = data.replace(b"theorem OMA.solution", b"theorem OMA.proved_" + name.encode())
            out = Path("Proofs") / f"{name}.lean"
        out.write_bytes(data)
        files.append(str(out))
    Path("modules").write_text("\n".join(files + ["Implication.lean", "Branches.lean"]) + "\n")
    print(f"{len(files)} OMA blobs matched")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run this check without -O")
    verify_archive(Path(sys.argv[1]))
    stage(Path(sys.argv[2]))
