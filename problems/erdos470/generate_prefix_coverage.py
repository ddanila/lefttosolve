"""Generate Lean checks for Erdős 470 first-factor coverage and empty groups."""

import argparse
from collections import defaultdict
import json
from math import isqrt


def first_choices():
    base, sigma, limit = 27 * 343 * 169, 40 * 400 * 183, 10**21
    p = 31
    while base * p**4 < limit and sigma * p**4 > 2 * base * (p - 1)**4:
        if all(p % d for d in range(2, isqrt(p) + 1)):
            e = 1
            while base * p**(e + 3) < limit:
                yield p, e
                e += 1
        p += 1


def emit_states(name, rows):
    data = ",\n  ".join(
        f"⟨{list(map(tuple, factors))}, {base}, {sigma}, {start}⟩"
        for factors, base, sigma, start, _ in rows
    )
    print(f"""
set_option maxRecDepth 16384 in
def {name} : List FinalPrimePrefix := [{data}]""")


def emit_empty_check(name):
    print(f"""
set_option maxRecDepth 16384 in
theorem {name}_empty : {name}.all (fun state => state.candidates.isEmpty) = true := by decide +kernel

#print axioms {name}_empty""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=argparse.FileType("r"))
    parser.add_argument("factors", nargs="+", help="first factors as prime,exponent")
    parser.add_argument("--coverage-only", action="store_true", help="skip empty-search replay")
    parser.add_argument("--empty-batch-size", type=int, help="check empty groups in smaller batches")
    args = parser.parse_args()
    if args.empty_batch_size is not None and (args.empty_batch_size <= 0 or args.coverage_only):
        parser.error("--empty-batch-size requires a positive size and empty-search replay")
    choices = list(first_choices())
    requested = []
    for factor in args.factors:
        try:
            pair = tuple(map(int, factor.split(",")))
        except ValueError:
            parser.error(f"invalid factor {factor!r}")
        if pair not in choices or pair in requested:
            parser.error(f"unknown or duplicate factor {factor!r}")
        requested.append(pair)
    groups = defaultdict(list)
    for row in map(json.loads, args.manifest):
        groups[tuple(row[0][0])].append(row)
    p, e = requested[0]
    namespace = f"PrefixCoverage_{p}_{e}"
    print(f"""import FixedPrimeCertificates

namespace {namespace}

open Erdos470Audit

theorem firstChoices :
    prefixPrimePowers (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) 31 =
      {choices} := by decide +kernel

def activeGroup (factor : ℕ × ℕ) : List FinalPrimePrefix :=
  (prefixesAfterFactor (10 ^ 21) 2 (27 * 343 * 169) (40 * 400 * 183) factor).filter
    (fun state => state.active (10 ^ 21))

#print axioms firstChoices""")
    if args.empty_batch_size:
        print("""
private theorem appendEmpty (left right : List FinalPrimePrefix)
    (leftEmpty : left.all (fun state => state.candidates.isEmpty) = true)
    (rightEmpty : right.all (fun state => state.candidates.isEmpty) = true) :
    (left ++ right).all (fun state => state.candidates.isEmpty) = true := by
  rw [List.all_append, leftEmpty, rightEmpty]
  rfl
""")
    for p, e in requested:
        rows = groups[p, e]
        name = f"group_{p}_{e}"
        empty = not args.coverage_only and all(row[-1] == 0 for row in rows)
        batches = []
        if rows and empty and args.empty_batch_size:
            size = args.empty_batch_size
            for offset in range(0, len(rows), size):
                batch = f"{name}_batch_{offset}"
                emit_states(batch, rows[offset:offset + size])
                emit_empty_check(batch)
                batches.append(batch)
            print(f"\ndef {name} : List FinalPrimePrefix := " + " ++ ".join(batches))
        else:
            emit_states(name, rows)
        print(f"""
set_option maxRecDepth 16384 in
theorem {name}_coverage : activeGroup ({p}, {e}) = {name} := by decide +kernel

#print axioms {name}_coverage""")
        if batches:
            proof = f"{batches[-1]}_empty"
            for batch in reversed(batches[:-1]):
                proof = f"appendEmpty {batch} _ {batch}_empty ({proof})"
            print(f"""
theorem {name}_empty : {name}.all (fun state => state.candidates.isEmpty) = true :=
  {proof}

#print axioms {name}_empty""")
        elif empty:
            emit_empty_check(name)

    print(f"\nend {namespace}")


if __name__ == "__main__":
    main()
