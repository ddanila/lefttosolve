"""Generate a balanced reduction and its proof files from the checked H1 certificate."""
import argparse
from dataclasses import dataclass
from math import prod
from pathlib import Path
import re


TARGET = "oeis-a059958.R1.H2.R1.H1"
PARENT = "OMA.R_oeis_a059958_R1_H2_R1.H1"
MODULE = "R_oeis_a059958_R1_H2_R1_H1_R1"
OPTIONS = "set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"
LEVELS = (11, 12, 13, 14)
CHECK = re.compile(
    r"(?P<block>" + re.escape(OPTIONS)
    + r"private def (?P<name>check(?P<level>\d+)_\d+) : "
    + r"(?P<claim>fastCached wheel cap\d+ \(rows\d+\.drop (?P<index>\d+)\) "
    + r"(?P<remaining>\d+) (?P<product>\d+) = true) := by decide \+kernel\n)"
)


@dataclass(frozen=True)
class Check:
    name: str
    claim: str
    block: str
    weight: int


def tested_quotients(primes, bound, index, remaining, value):
    if remaining == 0:
        return bound // value
    if len(primes) - index < remaining or value * prod(primes[index:index + remaining]) > bound:
        return 0
    return (
        tested_quotients(primes, bound, index + 1, remaining - 1, value * primes[index])
        + tested_quotients(primes, bound, index + 1, remaining, value)
    )


def divide(source):
    start = {level: source.index(f"private abbrev cap{level} :") for level in LEVELS}
    end = source.index("theorem OMA.solution")
    common = source[:start[LEVELS[0]]]
    static = {}
    certificates = {}
    checks = []
    for pos, level in enumerate(LEVELS):
        section = source[start[level]:start[LEVELS[pos + 1]] if pos + 1 < len(LEVELS) else end]
        matches = list(CHECK.finditer(section))
        if not matches or any(int(m["level"]) != level for m in matches):
            raise ValueError(f"Missing or mismatched checks at level {level}")
        bound = int(re.search(rf"private abbrev cap{level} : ℕ := (\d+)", section)[1])
        primes = tuple(map(int, re.search(
            rf"private def primeList{level} : List ℕ := \[([^\]]+)\]", source)[1].split(",")))
        for match in matches:
            weight = tested_quotients(primes, bound, int(match["index"]),
                                      int(match["remaining"]), int(match["product"]))
            checks.append(Check(match["name"], match["claim"], match["block"], weight))
        static[level], certificates[level] = CHECK.sub("", section).split(
            OPTIONS + f"private theorem cert{level}", 1)
    if len(checks) != 498:
        raise ValueError(f"Expected 498 checks, found {len(checks)}")
    return common, static, certificates, checks


def generate(source, output):
    common, static, certs, checks = divide(source)
    groups = [[] for _ in range(4)]
    totals = [0] * len(groups)
    for check in sorted(checks, key=lambda x: (-x.weight, x.name)):
        group = min(range(len(groups)), key=totals.__getitem__)
        groups[group].append(check)
        totals[group] += check.weight

    namespace = "OMA." + MODULE
    data = "\n".join(static.values())
    reduction = common + f"namespace {namespace}\n\n" + data
    for i, group in enumerate(groups, 1):
        conjunction = " ∧\n  ".join(check.claim for check in group)
        reduction += f"\n{OPTIONS}private def group{i} : Prop :=\n  {conjunction}\n"
    params = " ".join(f"(h{i} : group{i})" for i in range(1, 5))
    for level, certificate in certs.items():
        first, rest = certificate.split(":= by\n", 1)
        reduction += f"\n{OPTIONS}private theorem cert{level} {params}{first}:= by\n"
        for i, group in enumerate(groups, 1):
            names = ", ".join(check.name if check.name.startswith(f"check{level}_") else "_"
                              for check in group)
            reduction += f"  obtain ⟨{names}⟩ := h{i}\n"
        reduction += rest
    reduction += "\n" + "\n".join(f"def H{i} : Prop := group{i}" for i in range(1, 5))
    reduction += f"\n\ntheorem main : H1 → H2 → H3 → H4 → {PARENT} := by\n"
    reduction += "  intro h1 h2 h3 h4\n"
    reduction += "  exact"
    reduction += "  checkedCases " + " ".join(f"(cert{level} h1 h2 h3 h4)" for level in LEVELS)
    reduction += f"\n\nend {namespace}\n"

    reduction_dir = output / "reductions"
    reduction_dir.mkdir(parents=True, exist_ok=True)
    (reduction_dir / f"{TARGET}.R1.lean").write_text(reduction, encoding="utf-8")
    proof_dir = output / "proofs"
    proof_dir.mkdir(parents=True, exist_ok=True)
    computation = re.findall(
        r"^private def (?:nonsquare|mask\d+|fast|wheelMask|wheel|checkMultipliers|fastCached)\b"
        r".*?(?=^\s*(?:private|set_option|#print|open)\b|\Z)",
        common, re.MULTILINE | re.DOTALL)
    if len(computation) != 18:
        raise ValueError(f"Expected 18 computational definitions, found {len(computation)}")
    rows = "\n".join(part.split(OPTIONS + "private def rowsOk", 1)[0]
                     for part in static.values())
    for i, group in enumerate(groups, 1):
        proof = f"import OMAReductions.{MODULE}\n\n" + "\n".join(computation) + rows
        proof += "\n" + "\n".join(check.block for check in group)
        names = ",\n    ".join(check.name for check in group)
        proof += f"\n{OPTIONS}theorem OMA.solution : {namespace}.H{i} :=\n  ⟨{names}⟩\n"
        (proof_dir / f"{TARGET}.R1.H{i}.lean").write_text(proof, encoding="utf-8")
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print("Quotients per group:", generate(args.source.read_text(encoding="utf-8"), args.output))
