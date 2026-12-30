"""Verify the published records used for the Mandelbrot area comparison."""

import argparse
import hashlib
import json
from pathlib import Path


PAPER = "96e28e9171933ce47965346e875ab0ab43d496b01b063132baa0a7338bdc078e"
STATEMENT = "f3771bfda587f18961e4aa95a0ff1469e4ef06f8"
AUDIT = {
    "register/FILES.md": "2713faec1acb858a28aa17d1c11bde0666a27f63",
    "register/SOURCES.md": "b69bc9050c018cc4328883f1bb13bb1d6b902ef9",
    "manuscript/assessment.md": "16afd2ac10c100a06334cd5bfd75dd63bb73a8ae",
    "verification/d/d-area.md": "0a9751da9a022c01c48a3ad5b7352ce23755e63b",
    "FINDINGS.md": "fde02113150dbe5621a6b7c7ae7e0be8a6c5f5d7",
    "RELEASE.md": "41f64c2588ac28e17aa11572e0a0760d609af591",
}


def blob(path):
    data = path.read_bytes()
    header = b"blob " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(header + data).hexdigest()


def check(record, manuscript, audit, statement):
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    zen = json.loads(record.read_bytes())
    meta = zen["metadata"]
    assert str(zen["id"]) == "25506929" and zen["doi"] == "10.5281/zenodo.25506929"
    assert (meta["version"], meta["publication_date"]) == ("v3", "2026-12-21")
    assert meta["title"] == "The Mandelbrot set is locally connected"
    assert meta["creators"][0]["name"] == "Jaswal, Manvir"
    [pdf] = [f for f in zen["files"] if f["key"] == "jaswal-mandelbrot-locally-connected.pdf"]
    raw = manuscript.read_bytes()
    assert len(raw) == pdf["size"] == 2333010
    assert hashlib.sha256(raw).hexdigest() == PAPER
    assert pdf["checksum"] == "md5:" + hashlib.md5(raw, usedforsecurity=False).hexdigest()
    for path, digest in AUDIT.items():
        assert blob(audit / path) == digest, path
    section = (audit / "register/FILES.md").read_text().split("## M\n")[1].split("## ")[0]
    assert PAPER in section and pdf["key"] in section and "/25506929/" in section
    assert zen["doi"] in (audit / "register/SOURCES.md").read_text()
    assert "## E09" in (audit / "FINDINGS.md").read_text()
    assert "A published replacement" in (audit / "verification/d/d-area.md").read_text()
    assert blob(statement) == STATEMENT
    assert "volume_frontier_mandelbrotSet_eq_zero : volume (frontier mandelbrotSet) = 0" in (
        statement.read_text()
    )
    print("Jaswal v3, six audit files and the Formal Conjectures module match.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("record", "manuscript", "audit", "statement"):
        parser.add_argument(name, type=Path)
    check(**vars(parser.parse_args()))
