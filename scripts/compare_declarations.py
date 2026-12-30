"""Compare the local Lean declarations in two Conjectures.io task environments.

Read a pinned task-version.json and the JSON printed by closureJson in
conjectures-io/conjectures-validator. This checks local definitions and theorem
types only. A matching report does not verify a proof or equate two libraries.
"""
import argparse
import hashlib
import json
from pathlib import Path


def digest(obj):
    # conjectures-io/conjectures-validator, verifier/hashing.py, canonical_json_bytes
    text = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return "sha256:" + hashlib.sha256((text + "\n").encode()).hexdigest()


def index(rows):
    indexed = {}
    for row in rows:
        key = json.dumps(row["name"], ensure_ascii=False)
        if key in indexed:
            raise ValueError(f"duplicate declaration {key}")
        indexed[key] = row
    if not indexed:
        raise ValueError("empty declaration list")
    return indexed


def compare(task, closure):
    expected = task["dependency"]
    if digest(expected) != task["dependency_identity_sha256"]:
        raise ValueError("task identity mismatch")
    for field in ("theorem", "module"):
        if not expected[field] or expected[field] != closure[field]:
            raise ValueError(f"{field} mismatch")
    wanted = index(expected["local_constants"])
    found = index(closure["local_constants"])
    if found.keys() != wanted.keys():
        raise ValueError(f"declarations differ {sorted(found.keys() ^ wanted.keys())}")
    target = json.dumps(expected["theorem"], ensure_ascii=False)
    if target not in found:
        raise ValueError("missing target")
    for key, actual in found.items():
        value = actual["content"]
        if key == target and (value["kind"] != "theorem" or value["value"] is not None
                              or actual["module"] != expected["module"]):
            raise ValueError("expected the target theorem type only")
        if wanted[key] != {"name": actual["name"], "module": actual["module"],
                           "kind": value["kind"], "sha256": digest(value)}:
            raise ValueError(f"declaration mismatch {key}")
    return sorted(wanted.values(), key=lambda row: json.dumps(row["name"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("closure", type=Path)
    args = parser.parse_args()
    try:
        matched = compare(json.loads(args.task.read_bytes()), json.loads(args.closure.read_bytes()))
    except (OSError, KeyError, TypeError, ValueError) as err:
        parser.error(str(err))
    for row in matched:
        print(row["sha256"], json.dumps(row["name"], ensure_ascii=False))
    print(f"Matched {len(matched)} local declarations")


if __name__ == "__main__":
    main()
