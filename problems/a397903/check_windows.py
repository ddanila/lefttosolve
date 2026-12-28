"""Recheck finite ranges and metadata in @wzwzwz9394's A397903 release.

The table and anchor format are due to Elliot Glazer and contributors.
Read the pinned sources as data. This does not run Lean or audit its kernel.
"""

import hashlib
import re
import sys
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path


MANIFEST = "2f248b9437bd005947de0a7e580966feedbc800dd7c8ec93754f1615dc4ec4f9"
DECLS = "06e7000e6d0835eec3027981e898318305b1a3ded9ad48e030e30c4aafdcabbd"
OFFICIAL = "a8660bcbf6eb6b4988b8237bd550340868f3ff10"
FORBIDDEN = (11, 13, 23)
WIDTH = 1 << 20
LENGTH = 1311034
LOW = (32, 2097158)
HIGH = (4194310, 547356678)
H = 132000000000000


def require(ok, label):
    if not ok:
        raise ValueError(f"failed check for {label}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def inventory(root, official):
    manifest = root / "SHA256SUMS"
    require(digest(manifest) == MANIFEST, "release")
    for row in manifest.read_text().splitlines():
        expected, path = row.split("  ", 1)
        require(digest(root / path) == expected, path)
    audit = root / "Verification"
    target = official.read_bytes()
    require(blob(target) == OFFICIAL, "official statement revision")
    require(target == (audit / "Official.txt").read_bytes(), "site bytes")
    goal = target.decode().split("theorem main : ")[1].split(" := by")[0]
    definitions = target.decode().split("theorem main : ")[0].strip()
    require((root / "Statement397903.lean").read_text().startswith(definitions), "recursive primes")
    require("theorem main : " + goal + " := by\n  exact A397903.ofRH GoldbachOpenAI.rh GoldbachOpenAI.grh"
            in (root / "Result.lean").read_text(), "root application")
    sources = {}
    for row in (audit / "Modules.tsv").read_text().splitlines()[1:]:
        name, _, expected, _ = row.split("\t")
        path = root / (name.replace(".", "/") + ".lean")
        require(digest(path) == expected, name)
        sources[name] = path
    upstream = (audit / "Upstream.tsv").read_text().splitlines()[1:]
    checked = set()
    for row in upstream:
        expected, file = row.split("\t")
        path = root / file
        require(blob(path.read_bytes()) == expected, file)
        checked.add(path)
    require(len(checked) == len(upstream) == 1205 and checked <= set(sources.values()),
            "upstream inventory")
    builds = [r.split("\t") for r in (audit / "Build.tsv").read_text().splitlines()[1:]]
    require(len(sources) == len(builds) == 1221 and all(r[2] == "0" for r in builds)
            and {r[1] for r in builds} == sources.keys(), "build inventory")
    trace = audit / "ReachedDeclarations.tsv"
    require(digest(trace) == DECLS, "declaration list")
    decls = dict(row.split("\t") for row in trace.read_text().splitlines())
    counts = Counter(decls.values())
    totals = (audit / "Reachable.tsv").read_text().splitlines()[1:]
    require(len(decls) == 141167 and len(counts) == 4510 and "sorryAx" not in decls, "trace")
    require(counts == {k: int(v) for k, v in (r.split("\t") for r in totals)}, "module counts")
    require(sum(counts[k] for k in sources) == 24148, "local declarations")
    require(len(counts.keys() & sources.keys()) == 1144, "reached release modules")
    require(sum(p.stat().st_size for k, p in sources.items() if k in counts) == 8514491,
            "reached sources")
    for name in ("OMA.S_oeis_a397903.main", "A397903.recover", "A397903.windowLow",
                 "A397903.windowHigh", "A397903.intermediate", "A397903.large",
                 "A397903.assemble", "A397903.ofRH", "GoldbachOpenAI.rh", "GoldbachOpenAI.grh",
                 "OAI.NumberTheory.GRH.generalized_riemann_hypothesis",
                 "OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis"):
        require(decls[name] in sources, name)
    print(f"{len(sources)} modules, {len(decls)} declaration names, exact site target")


def trial_divisors():
    # One independent sieve supplies both the entire table and divisors
    # for checking each of the larger primes by trial division.
    odds = bytearray(b"\1") * LENGTH
    for i in range(isqrt(2 * LENGTH + 1) // 2):
        if odds[i]:
            p = 2 * i + 3
            start = (p * p - 3) // 2
            odds[start::p] = bytes(len(odds[start::p]))
    divisors = [3 + 2 * i for i in range(14000) if odds[i]]
    bits = bytearray((LENGTH + 7) // 8)
    for i, prime in enumerate(odds):
        if prime:
            bits[i // 8] |= 1 << (i % 8)
    return divisors, int.from_bytes(bits, "little")


def prime(p, divisors):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    for d in divisors:
        if d * d > p:
            return True
        if p % d == 0:
            return False
    raise ValueError("insufficient divisors")


def unpack(text, count, width):
    data = int(text, 16)
    require(data.bit_length() <= count * width, "packed indices")
    return [(data >> (width * k)) % (1 << width) for k in range(count)]


def check_low(root, bits):
    low = (root / "LowWindow.lean").read_text()
    code, = re.findall(r'gridHex% "([a-f0-9]+)"', low)
    indices = unpack(code, 106, 16)
    require(len(set(indices)) == 106 and max(indices) == 299, "low anchors")
    cover = 0
    for i in indices:
        require((bits >> i) & 1, i)
        # n = 6 + 2*j, first prime 3 + 2*i, second index j-i > i.
        cover |= (bits & ~((1 << (i + 1)) - 1)) << i
    lo, hi = LOW
    mask = (1 << ((hi - 6) // 2)) - (1 << ((lo - 6) // 2))
    require((cover & mask) == mask, "low window")
    print(f"{mask.bit_count()} even integers in [{lo}, {hi})")


def check_high(root, bits, divisors):
    lo, hi = HIGH
    n = lo
    mask = (1 << WIDTH) - 1
    anchors = 0
    for shard in range(4):
        source = (root / f"Window{shard}.lean").read_text()
        blocks = re.split(r"private theorem p\d+_\d+ : Coverage ", source)[1:]
        require(blocks, f"shard {shard}")
        for block in blocks:
            start, end = map(int, block.split()[:2])
            require(n == start, start)
            for count, code in re.findall(r'\((\d+), gridHex% "([a-f0-9]+)"\)', block):
                cover = 0
                for base in unpack(code, int(count), 18):
                    for offset in (0, 105, 210, 315):
                        v = base + offset
                        p = n - 3 - 2 * v
                        largest = 3 + 2 * (WIDTH - 1 + v)
                        require(WIDTH + v <= LENGTH and p > max(largest, 23), (n, v))
                        require(prime(p, divisors), p)
                        # Every set bit j means n + 2*j = p + (3 + 2*(j+v)).
                        cover |= bits >> v
                        anchors += 1
                require((cover & mask) == mask, n)
                n += 2 * WIDTH
            require(n == end, end)
    require(n == hi, "high window")
    print(f"{(hi - lo)//2} even integers in [{lo}, {hi}), {anchors} anchor tests")


def check_odd(root, divisors):
    source = (root / "Finite397903.lean").read_text()
    triples = re.findall(r"exact ⟨(\d+),(\d+),(\d+),by unfold Allowed", source)
    targets = set()
    for row in triples:
        parts = set(map(int, row))
        require(len(parts) == 3 and all(prime(p, divisors) and p not in FORBIDDEN
                                      for p in parts), row)
        targets.add(sum(parts))
    require(targets == {p for p in range(24, 69) if prime(p, divisors)}, "small triples")
    for label, (lo, hi), start, end in [("Low", LOW, 69, 9678691),
                                        ("High", HIGH, 9678691, 1100000000)]:
        body = source.split("chain_sound window" + label)[1].split("]")[0].split("[")[1]
        for p in map(int, body.split(",")):
            require(prime(p, divisors) and p > 23 and p + lo <= start, p)
            # n-p < p keeps the odd anchor different from both summands.
            stop = min(2 * p, p + hi)
            require(stop > start, (p, stop))
            start = stop
        require(end <= start, label)
    require(1100000000 - HIGH[0] >= 10**9 and H <= 11490000**2, "nearby prime range")
    require(100 * HIGH[0] + 4646 * 11490000 < 100 * HIGH[1] < 50 * 1100000000,
            "nearby prime margin")
    print("10 small primes, all odd 69..1099999999, middle range constants")


def check_tail():
    # Relative to N^2. The analytic input gives log(N)^4 <= .098 sqrt(N)
    # for N >= H, and log(N) >= 32.5.
    q = Fraction
    gain = q(".22") - q(".43") * q(".505")
    require(gain == q(".00285"), "major and minor arcs")
    require(12 * q(".098") / q("32.5") ** 2 < q(".0012"), "nonprimes")
    require(H >= 10000 ** 2 and 24 * q(".098") / 10000 < q(".001"),
            "equal or forbidden primes")
    require(q(".0012") + q(".001") == q(".0022") < gain, "strict gain")
    print("relative loss <= 0.0022 < 0.00285, given the published estimates")


def main(root, official):
    inventory(root, official)
    divisors, bits = trial_divisors()
    table = (root / "MiniRowsSource.lean").read_text()
    value, = re.findall(r'def bits : Nat := gridBlocks% "([a-f0-9]+)"', table)
    require(bits == int(value, 16) and bits.bit_count() == 191349, "prime table")
    for p in FORBIDDEN:
        bits &= ~(1 << ((p - 3) // 2))
    check_low(root, bits)
    check_high(root, bits, divisors)
    check_odd(root, divisors)
    check_tail()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_windows.py RELEASE_DIR oeis-a397903.lean")
    main(*map(Path, sys.argv[1:]))
