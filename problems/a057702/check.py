"""Reproduce the Lean checkpoints and independently check both finite claims."""
import ast
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]
source = (root / "proofs/oeis-a057702.R2.H1.lean").read_text()
checkpoints = {int(i): ast.literal_eval(xs) for i, xs in re.findall(
    r"^def stage(\d+) : List ℕ := (\[.*\])$", source, re.MULTILINE)}
if sorted(checkpoints) != [3, *range(10, 107, 8)]:
    raise ValueError("Unexpected checkpoint indices")

values = list(range(1, 7041, 2))
for i in range(1, 107):
    step = values[i]
    if step <= i:
        raise ValueError(f"Sieve guard failed at round {i}")
    values = [x for j, x in enumerate(values, 1) if j % step]
    if i in checkpoints and values != checkpoints[i]:
        raise ValueError(f"Different survivors at round {i}")

pool = set(values)
twins = {x for x in pool if x - 2 in pool or x + 2 in pool}
excluded = ast.literal_eval(source.split("def excluded : List ℕ :=")[1].split("theorem")[0]
                            .split("set_option")[0].strip())
if len(set(excluded)) != 63:
    raise ValueError("Expected 63 distinct exclusions")
for n in excluded:
    if n <= 0 or n % 2 or n > 7038 or any(n - x in twins for x in twins):
        raise ValueError(f"Not certified at this depth: {n}")
print(f"{len(pool)} survivors, {len(twins)} possible twins, {len(excluded)} exclusions")

second = (root / "proofs/oeis-a057702.R2.H2.lean").read_text()
extended = {int(i): ast.literal_eval(xs) for i, xs in re.findall(
    r"^def stage(\d+) : List ℕ := (\[.*\])$", second, re.MULTILINE)}
if sorted(extended) != [*sorted(checkpoints), 114, 122, 128] or any(
        extended[i] != xs for i, xs in checkpoints.items()):
    raise ValueError("Inconsistent checkpoint lists")
for i in range(107, 129):
    step = values[i]
    if step <= i:
        raise ValueError(f"Sieve guard failed at round {i}")
    values = [x for j, x in enumerate(values, 1) if j % step]
    if i in extended and values != extended[i]:
        raise ValueError(f"Different survivors at round {i}")
if any(s <= len(values) for s in values[129:]):
    raise ValueError("Sieve has not stabilized")
pool = set(values)
twins = {x for x in pool if x - 2 in pool or x + 2 in pool}
sums = {x + y for x in twins for y in twins}
holes = sorted(set(range(2, 7039, 2)) - sums)
listed = ast.literal_eval(second.split("def excluded : List ℕ :=")[1].split("set_option")[0].strip())
if holes != excluded or holes != listed:
    raise ValueError("Finite complement differs from the stated list")
print(f"{len(pool)} lucky numbers, {len(twins)} twins, {3519 - len(holes)} represented evens")
