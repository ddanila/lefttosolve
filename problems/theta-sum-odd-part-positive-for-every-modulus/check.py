"""Independent finite checks and the audit of Renneson's v1.0.0 records."""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json
import re


def floor_sum(count, modulus, a, b=0):
    """Sum floor((a*j + b)/modulus) over 0 <= j < count."""
    s = 0
    while True:
        t, a = divmod(a, modulus)
        u, b = divmod(b, modulus)
        s += t * (count * (count - 1) // 2) + u * count
        if a * count + b < modulus:
            return s
        count, b = divmod(a * count + b, modulus)
        modulus, a = a, modulus


def row(h, k):
    # For q = floor((h+k)*j/k) the summand is -1 + 2*q - 4*floor(q/2).
    # Pair j with k-j in the middle sum and count gcd(h,k)-1 exact divisions.
    return (h + k - 2) * (k - 1) + gcd(h, k) - 1 - 4 * floor_sum(k, 2 * k, h + k)


def direct(h, k):
    return sum((-1) ** (j + 1 + h * j // k) for j in range(1, k))


def check_values(limit):
    primes = 0
    answers = {}
    for k in range(2, limit + 1):
        p = all(k % i for i in range(2, isqrt(k) + 1))
        if not (p or k == 945 or k <= 128):
            continue
        rows = [row(h, k) for h in range(1, k)]
        if k <= 128 or k == 945:
            assert rows == [direct(h, k) for h in range(1, k)]
        total = sum(rows)
        part = sum(v for h, v in enumerate(rows, 1) if (h + k) % 2)
        if p:
            # log(k) < bit_length(k), so these integer tests suffice.
            assert total == part
            assert 1250 * total > k and 46250 * total > k * k.bit_length()
            primes += 1
        if k in (2, 3, 5, 9, 945):
            answers[k] = (total, part)
    assert answers == {2: (1, 1), 3: (2, 2), 5: (4, 4), 9: (8, 10), 945: (-296, 3498)}
    print(f"Both bounds for {primes} primes through {limit}, small examples {answers}")


def check_package(root):
    # root is the directory extracted from the published verification.zip.
    manifest = (root / "SHA256SUMS").read_text().splitlines()
    hashes = {}
    for line in manifest:
        digest, name = line.split(maxsplit=1)
        name = name.removeprefix("*")
        assert name not in hashes
        assert (root / name).resolve().is_relative_to(root.resolve())
        assert sha256((root / name).read_bytes()).hexdigest() == digest
        hashes[name] = digest
    assert len(hashes) == 1441
    lean = root / "lean"
    out = lean / "output" / "lean"
    doc = json.loads((out / "prime-replay.json").read_bytes())
    assert doc["logical_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    assert doc["native_decisions"] == 100
    deps = set()
    modules = doc["research_modules"]
    assert len(modules) == len({m["name"] for m in modules}) == 105
    for m in modules:
        assert m["source"] == m["name"].replace(".", "/") + ".lean"
        assert sha256((lean / m["source"]).read_bytes()).hexdigest() == m["source_sha256"]
        for c in m["native_checks"]:
            assert c["theorem"] and c["proposition"]
            assert c["axiom"] not in deps
            deps.add(c["axiom"])
    axioms = (out / "prime-axioms.txt").read_bytes()
    assert sha256(axioms).hexdigest() == doc["axiom_report_sha256"]
    assert sha256((lean / doc["inspection"]).read_bytes()).hexdigest() == doc["inspection_sha256"]
    assert len(deps) == 100
    assert deps == set(re.findall(r"[\w.]+\._native\.native_decide\.ax_\d+_\d+", axioms.decode()))
    outside = {c["axiom"] for c in doc["additional_checks_outside_theorem_dependencies"]}
    assert len(outside) == 3 and not (deps & outside)
    print(f"{len(hashes)} file hashes, {len(modules)} research modules, {len(deps)} native decisions")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that verification is enabled.")
    args = ArgumentParser()
    args.add_argument("--verification", type=Path)
    args.add_argument("--limit", type=int, default=4096)
    opts = args.parse_args()
    if opts.verification:
        check_package(opts.verification)
    check_values(opts.limit)
