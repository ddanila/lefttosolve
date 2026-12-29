"""Audit the authors' verification archive as data, without executing any of it."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
from zipfile import ZipFile

ARCHIVE = "f698397661362859bc7c239bc0814de949ccefdc83fa3a598e2a86d55cf66ce5"
EVIDENCE = "33cc75661a43c851c88f3364f3cb62c8f2e0dcafdc420ffe34cf839556ce9260"
PREFIX = "NOTT-native-decide/"
LEAN = "RankTransfer.lean"


def digest(data):
    return sha256(data).hexdigest()


def verify(path, parent):
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    data = parent.read_bytes()
    assert digest(data) == "8723405dda370174f82b3ef3e5bdd68289ef63f8a68a14a9e817b56c709f0aaa"
    proof = Path(__file__).with_name(LEAN).read_text()
    h2 = data.decode().split("def H2 : Prop :=")[1].split("\n\n")[0]
    assert proof.split("def H2 : Prop :=")[1].split("\n\n")[0] == h2
    print("Matched the exact H2 from the pinned parent.")
    assert digest(path.read_bytes()) == ARCHIVE, "archive differs from pinned release"
    with ZipFile(path) as src:
        def read(name):
            return src.read(PREFIX + name)

        sums = {}
        for line in read("SHA256SUMS").decode().splitlines():
            checksum, name = line.split("  ", 1)
            assert name not in sums
            assert digest(read(name)) == checksum, name
            sums[name] = checksum
        assert len(src.namelist()) == len(set(src.namelist())) == 1336
        assert set(src.namelist()) == {PREFIX + name for name in [*sums, "SHA256SUMS"]}
        print(f"Matched {len(sums):,} files to SHA256SUMS.")

        sources = {}
        for line in read("modules.txt").decode().splitlines():
            directory, *modules = line.split()
            for name in modules:
                assert name not in sources
                sources[name] = f"{directory}/{name}.lean"
        groups = ["reports/staged.json", "reports/native/audit.json"]
        modules = [m for f in groups for m in json.loads(read(f))["modules"]]
        assert len(sources) == len(modules) == 638
        assert {m["module"] for m in modules} == set(sources)
        for mod in modules:
            name = mod["module"]
            assert sums[sources[name]] == mod["source"], name
            if "log" in mod:
                group = "native" if sources[name].startswith("native/") else "kernel"
                assert sums[f"reports/{group}/{name}.log"] == mod["log"]
        print("Matched all 638 Lean module hashes.")

        evidence = lzma.decompress(read("data/evidence.txt.xz"), memlimit=256 << 20)
        assert digest(evidence) == EVIDENCE == read("data/evidence.sha256").decode().strip()
        cases = evidence.splitlines()
        assert len(cases) == 11102
        parts = json.loads(read("native/parts.json"))
        begin = 0
        names = []
        for part in parts:
            name = part["name"]
            names.append(name)
            data = read(sources[name])
            assert digest(data) == part["sha256"]
            end = part["last"]
            assert part["first"] == begin + 1 and begin < end
            (payload,) = re.findall(rb'^def payload : String := (".*")$', data, re.M)
            block = b"\n".join(cases[begin:end])
            assert len(block) + 1 == part["bytes"] and json.loads(payload).encode() == block
            assert f"validate payload {end - begin} = true := by native_decide".encode() in data
            begin = end
        certificate = read("native/NativeCertificate.lean").decode()
        assert re.findall(r"(NativePart[0-9S]+)\.result", certificate) == names
        assert "theorem count : assembled.items.length = 11102" in certificate
        assert "theorem ordered : coverage assembled = true := by native_decide" in certificate
        assert begin == len(cases)
        print(f"Matched all {begin:,} rows in the {len(parts)} ordered certificate parts.")

        def clean(s):
            return re.sub(r"\s+", "", s)

        theorem = read("native/NativeTheorem.lean").decode()
        assert "Thirds.conjecture ks checked o w l nonchain" in theorem
        assert "theorem conjecture (ks : LogConcavity)" in theorem
        log = read("reports/native/NativeTheorem.log").decode()
        assert ("'Insertion.NativeProof.conjecture' depends on axioms: "
                "[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]") in log
        declarations = {
            "Rank": ("structure Strict", "structure Listing"),
            "Enumerate": ("structure Roster",),
            "Extensions": ("structure Enumerates",),
            "MainGap": ("def number",),
            "ThirdCounts": ("def Apart",),
            "Statement": ("def distance", "def LogConcavity"),
        }
        for module, headers in declarations.items():
            body = read(sources[module]).decode()
            for header in headers:
                start = body.index(header)
                fragment = body[start:].split("\n\n")[0]
                if header == "structure Strict":
                    fragment = fragment.replace("β", "α")
                if header in ("structure Enumerates", "structure Roster"):
                    fragment = fragment.replace("{α : Type}", "")
                assert clean(fragment) in clean(proof), header
        print("Matched the eight definitions used to translate the paper's rank counts.")
        assert clean(theorem.split("(nonchain : ∃ x y, Apart R x y) :")[1]
                     .split(":=")[0]) in clean(proof)
        print("Matched the published conclusion and Kahn–Saks input to the local comparison.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("parent", type=Path)
    opts = parser.parse_args()
    verify(opts.archive, opts.parent)
