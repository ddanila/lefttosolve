"""Extract the pinned Lean table and verify its two OEIS sources."""

import hashlib
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse(text):
    blocks = re.findall(r"^private def tableBlock(\d+) : Array ℕ := #\[([^\]]+)\]$",
                        text, re.MULTILINE)
    require(len(blocks) == 157, "wrong number of blocks")
    numbers = []
    for pos, (tag, row) in enumerate(blocks):
        require(pos == int(tag), "block order")
        values = list(map(int, row.split(",")))
        require(len(values) == (64 if pos < 156 else 17), "block length")
        numbers.extend(values)
    index = text.split("\ndef proposedBlocks : ", 1)[1].split("\ndef proposed (", 1)[0]
    groups = re.findall(r"#\[(tableBlock[\w, ]+)\]", index)
    require(len(groups) == 10, "group count")
    for pos, group in enumerate(groups):
        labels = group.split(", ")
        require(labels == [f"tableBlock{i}" for i in range(16*pos, min(16*pos+16,157))],
                "block lookup")
    require("proposedBlocks[index.val / 1024]?" in text, "group lookup")
    require("group[index.val / 64 % 16]?" in text, "element lookup")
    require("block[index.val % 64]?" in text, "offset lookup")
    require(len(numbers) == 10001, "table size")
    return numbers


def read_oeis(text):
    parsed = []
    for line in text.splitlines():
        line = line.partition("#")[0].strip()
        if line:
            index, n = map(int, line.split())
            require(index == len(parsed), "missing or duplicated index")
            parsed.append(n)
    return parsed


def load(lean, full, prefix):
    raw = lean.read_bytes()
    require(hashlib.sha256(raw).hexdigest() ==
            "97b1447b5731863a6bb202b1896e3ac44e437af1543e836f3ada1bb02963b08a",
            "expected the pinned upstream statement")
    numbers = parse(raw.decode())
    require(read_oeis(full.read_text()) == numbers, "full OEIS table mismatch")
    require(read_oeis(prefix.read_text()) == numbers[:1741], "published prefix mismatch")
    series = "".join(f"{n}\n" for n in numbers)
    require(hashlib.sha256(series.encode()).hexdigest() ==
            "ceae91a05b53feb81b21a1a470e5af947699806debd788455dbda07ac19f28a4",
            "numbers differ")
    return series


if __name__ == "__main__":
    sys.stdout.write(load(*(Path(p) for p in sys.argv[1:])))
