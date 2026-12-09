"""Generate Lean witness replay and coverage for one Erdős 470 first-factor group."""

import argparse
from collections import defaultdict
import json
from pathlib import Path


def emit_split_batch(batch, rendered):
    declarations = []
    names = []
    for index, (data, count) in enumerate(rendered):
        name = f"{batch}_cover_{index}"
        names.append(name)
        declarations.append(f"set_option maxRecDepth 16384 in\ndef {name} : FinalPrimeWitnessCover := {data}\n")
        for i in range(count):
            declarations.append(f"""set_option maxRecDepth 16384 in
theorem {name}_interval_{i} :
    {name}.checkInterval {i} ({name}.intervals[{i}]'(by decide)) = true := by decide +kernel
""")
        cases = "\n".join(f"  · exact {name}_interval_{i}" for i in range(count))
        declarations.append(f"""theorem {name}_checked : {name}.check = true := by
  apply {name}.check_of_intervals (by decide +kernel)
  intro i hi
  change i < {count} at hi
  interval_cases i
{cases}
""")
    proof = ", ".join(f"{name}_checked" for name in names)
    declarations.append(f"""def {batch} : List FinalPrimeWitnessCover := [{", ".join(names)}]

theorem {batch}_checked : {batch}.all FinalPrimeWitnessCover.check = true := by
  simp only [{batch}, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨{proof}, True.intro⟩
""")
    return "\n".join(declarations)


def emit_group(prefix, states, witnesses, width, batch_size, module_dir, batches_per_module, split_batches):
    p, e = prefix[0]
    namespace = "WitnessReplay_" + "_".join(f"{q}_{k}" for q, k in prefix)
    extra = f" && decide (state.factors.take {len(prefix)} = {prefix})" if len(prefix) > 1 else ""
    interval_import = "\nimport Mathlib.Tactic.IntervalCases" if split_batches else ""
    header = f"""import FixedPrimeCertificates{interval_import}

namespace {namespace}

open Erdos470Audit
"""
    append_proof = """
private theorem appendChecks (left right : List FinalPrimeWitnessCover)
    (leftChecked : left.all FinalPrimeWitnessCover.check = true)
    (rightChecked : right.all FinalPrimeWitnessCover.check = true) :
    (left ++ right).all FinalPrimeWitnessCover.check = true := by
  rw [List.all_append, leftChecked, rightChecked]
  rfl
"""
    batches = []
    declarations = []
    for offset in range(0, len(states), batch_size):
        batch = f"witnessBatch_{offset}"
        batches.append(batch)
        rendered = [render_state(state, witnesses[tuple(map(tuple, state[0]))], width)
                    for state in states[offset:offset + batch_size]]
        if offset in split_batches:
            declarations.append(emit_split_batch(batch, rendered))
            continue
        data = ",\n  ".join(row for row, _ in rendered)
        declarations.append(f"""set_option maxRecDepth 16384 in
def {batch} : List FinalPrimeWitnessCover := [{data}]

set_option maxRecDepth 16384 in
theorem {batch}_checked : {batch}.all FinalPrimeWitnessCover.check = true := by decide +kernel
""")
    proof = f"{batches[-1]}_checked"
    for batch in reversed(batches[:-1]):
        proof = f"appendChecks {batch} _ {batch}_checked ({proof})"
    assembly = f"""def covers : List FinalPrimeWitnessCover := {" ++ ".join(batches)}

theorem checked : covers.all FinalPrimeWitnessCover.check = true :=
  {proof}

def expectedStates : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) ({p}, {e})).filter
    (fun state => state.active (10 ^ 21){extra})

set_option maxRecDepth 16384 in
theorem coverage : covers.map FinalPrimeWitnessCover.state = expectedStates := by decide +kernel

theorem groupPseudoperfect (state : FinalPrimePrefix) (found : state ∈ expectedStates)
    (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 state.base state.baseSigma state.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ state.factors ++ [last]) = true)
    (primes : ∀ x ∈ fixedPrimePrefix ++ state.factors ++ [last], x.1.Prime)
    (ordered : (fixedPrimePrefix ++ state.factors ++ [last]).Pairwise (fun a b => a.1 < b.1)) :
    (((fixedPrimePrefix ++ state.factors ++ [last]).map
      fun x : ℕ × ℕ => x.1 ^ x.2).prod).Pseudoperfect := by
  rw [← coverage] at found
  obtain ⟨cover, hcover, rfl⟩ := List.mem_map.mp found
  exact cover.sound (List.all_eq_true.mp checked cover hcover) last member deficient primes ordered

#print axioms groupPseudoperfect

end {namespace}"""
    if module_dir is None:
        print(header + append_proof + "\n".join(declarations) + assembly)
        return
    module_dir.mkdir(parents=True, exist_ok=True)
    imports = []
    for offset in range(0, len(declarations), batches_per_module):
        name = f"{namespace}_Part{offset}"
        imports.append(f"import {name}")
        code = "\n".join(declarations[offset:offset + batches_per_module])
        (module_dir / f"{name}.lean").write_text(header + code + f"\nend {namespace}\n")
    root = "\n".join(imports) + "\n" + header
    (module_dir / f"{namespace}.lean").write_text(root + append_proof + assembly)


def render_state(state, witnesses, width):
    factors, base, sigma, start, count = state
    gap = 2 * base - sigma
    stop = min((10**21 + base - 1) // base, (2 * base + gap - 1) // gap)
    if stop <= start or len(witnesses) != count:
        raise ValueError(f"state and witnesses disagree for {factors}")
    intervals = [[] for _ in range((stop - start + width - 1) // width)]
    for (p, e), witness in witnesses:
        if not start <= p < stop:
            raise ValueError(f"final prime {p} lies outside the cutoff for {factors}")
        intervals[(p - start) // width].append(f"(({p}, {e}), {witness})")
    data = ", ".join(f"[{', '.join(rows)}]" for rows in intervals)
    return f"⟨⟨{list(map(tuple, factors))}, {base}, {sigma}, {start}⟩, {width}, [{data}]⟩", len(intervals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=argparse.FileType("r"))
    parser.add_argument("witnesses", type=argparse.FileType("r"))
    parser.add_argument("prime", type=int)
    parser.add_argument("exponent", type=int)
    parser.add_argument("--next-factor", nargs=2, type=int, action="append", default=[],
                        metavar=("PRIME", "EXPONENT"), help="restrict the next prefix factor")
    parser.add_argument("--width", type=int, default=1000)
    parser.add_argument("--batch-size", type=int, default=8)
    parser.add_argument("--module-dir", type=Path, help="write separate replay modules and an assembly file")
    parser.add_argument("--batches-per-module", type=int, default=8)
    parser.add_argument("--split-batch", type=int, action="append", default=[],
                        help="prove intervals separately for the batch at this zero-based state offset")
    args = parser.parse_args()
    if min(args.width, args.batch_size, args.batches_per_module) <= 0:
        parser.error("width, batch size, and batches per module must be positive")
    prefix = [(args.prime, args.exponent), *map(tuple, args.next_factor)]
    if len(prefix) > 3:
        parser.error("at most three prefix factors can be fixed")
    size = len(prefix)
    states = [row for row in map(json.loads, args.manifest) if list(map(tuple, row[0][:size])) == prefix]
    if not states:
        parser.error("prefix has no active states in the manifest")

    if any(i < 0 or i >= len(states) or i % args.batch_size for i in args.split_batch):
        parser.error("--split-batch must name a batch offset in the selected states")

    witnesses = defaultdict(list)
    for factors, witness in map(json.loads, args.witnesses):
        if list(map(tuple, factors[3:3 + size])) == prefix:
            witnesses[tuple(map(tuple, factors[3:6]))].append((factors[6], witness))
    keys = {tuple(map(tuple, state[0])) for state in states}
    if set(witnesses) - keys:
        parser.error("witnesses contain a prefix absent from the manifest")
    emit_group(prefix, states, witnesses, args.width, args.batch_size,
               args.module_dir, args.batches_per_module, args.split_batch)


if __name__ == "__main__":
    main()
