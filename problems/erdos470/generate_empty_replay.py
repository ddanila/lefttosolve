"""Generate a Lean replay for a slice of the empty final-prime searches."""

import argparse
import json


def emit_interval_replay(offset, row, width):
    factors, base, sigma, start, _ = row
    gap = 2 * base - sigma
    limit = 10**21
    stop = min((2 * base + gap - 1) // gap, (limit + base - 1) // base)
    count = (stop - start + width - 1) // width
    pairs = ", ".join(f"({p}, {e})" for p, e in factors)
    name = f"emptyFinalPrefix_{offset}"
    print(f"""import FixedPrimeCertificates
import Mathlib.Tactic.IntervalCases

open Erdos470Audit

def {name} : FinalPrimePrefix := ⟨[{pairs}], {base}, {sigma}, {start}⟩
""")
    for i in range(count):
        print(f"""set_option maxRecDepth 16384 in
theorem {name}_interval_{i} :
    ({name}.intervalCandidates {width} {i}).isEmpty = true := by decide +kernel
""")
    print(f"""theorem {name}_no_candidate (last : ℕ × ℕ)
    (member : [last] ∈ enumerateSuffix (10 ^ 21) 1 {name}.base {name}.baseSigma {name}.start)
    (deficient : checkMaximalDeficiency (fixedPrimePrefix ++ {name}.factors ++ [last]) = true) :
    False := by
  apply {name}.no_candidate_of_empty_intervals (width := {width}) (count := {count})
    (by decide) (by decide) _ last member deficient
  intro i hi
  interval_cases i""")
    for i in range(count):
        print(f"  · exact {name}_interval_{i}")
    print(f"\n#print axioms {name}_no_candidate")


def divisor_cutoff_rows(empty):
    for factors, base, sigma, start, _ in empty:
        stop = (10**21 + base - 1) // base
        for p, exponent in [(3, 3), (7, 3), (13, 2)] + list(map(tuple, factors)):
            smaller_sum = sum(p**k for k in range(exponent))
            value = sigma // (smaller_sum + p**exponent) * smaller_sum
            if max(2 * (base // p) - value, 0) * (stop - 1) <= value:
                pairs = ", ".join(f"({q}, {e})" for q, e in factors)
                yield f"(⟨[{pairs}], {base}, {sigma}, {start}⟩, {p}, {value}, {stop})"
                break


def emit_divisor_cutoff_replay(offset, rows):
    print("import FixedPrimeCertificates\n\nopen Erdos470Audit")
    for start in range(0, len(rows), 32):
        batch = ",\n  ".join(rows[start:start + 32])
        name = f"cutoffRows_{offset + start}"
        print(f"""
def {name} : List (FinalPrimePrefix × ℕ × ℕ × ℕ) :=
  [{batch}]

set_option maxRecDepth 16384 in
theorem {name}_checked :
    {name}.all (fun (state, d, value, stop) => state.checkDivisorCutoff d value stop) =
      true := by decide +kernel

#print axioms {name}_checked
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=argparse.FileType("r"))
    parser.add_argument("offset", type=int, help="first row among the empty searches, starting at zero")
    parser.add_argument("count", type=int, help="number of empty searches to replay")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--divisor-cutoff", action="store_true",
                       help="select only searches with a divisor cutoff and emit arithmetic checks")
    modes.add_argument("--interval-width", type=int, help="split a single empty search into prime intervals")
    args = parser.parse_args()
    if args.offset < 0 or args.count <= 0:
        parser.error("offset must be nonnegative and count must be positive")

    empty = [row for row in map(json.loads, args.manifest) if row[-1] == 0]
    if args.divisor_cutoff:
        rows = list(divisor_cutoff_rows(empty))
        batch = rows[args.offset:args.offset + args.count]
        if len(batch) != args.count:
            parser.error(f"requested slice exceeds the {len(rows)} divisor-cutoff searches")
        emit_divisor_cutoff_replay(args.offset, batch)
        return
    batch = empty[args.offset:args.offset + args.count]
    if len(batch) != args.count:
        parser.error(f"requested slice exceeds the {len(empty)} empty searches")

    if args.interval_width is not None:
        if args.interval_width <= 0 or args.count != 1:
            parser.error("--interval-width requires a positive width and count 1")
        emit_interval_replay(args.offset, batch[0], args.interval_width)
        return

    states = []
    for factors, base, sigma, start, _ in batch:
        pairs = ", ".join(f"({p}, {e})" for p, e in factors)
        states.append(f"⟨[{pairs}], {base}, {sigma}, {start}⟩")
    rows = ",\n  ".join(states)
    name = f"emptyFinalPrefixes_{args.offset}_{args.count}"
    print(f"""import FixedPrimeCertificates

open Erdos470Audit

def {name} : List FinalPrimePrefix :=
  [{rows}]

set_option maxRecDepth 16384 in
theorem {name}_checked :
    {name}.all (fun state => state.candidates.isEmpty) = true := by
  decide +kernel

#print axioms {name}_checked
""")


if __name__ == "__main__":
    main()
