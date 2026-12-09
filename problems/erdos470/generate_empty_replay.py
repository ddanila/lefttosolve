"""Generate a Lean replay for a slice of the empty final-prime searches."""

import argparse
import json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=argparse.FileType("r"))
    parser.add_argument("offset", type=int, help="first row among the empty searches, starting at zero")
    parser.add_argument("count", type=int, help="number of empty searches to replay")
    args = parser.parse_args()
    if args.offset < 0 or args.count <= 0:
        parser.error("offset must be nonnegative and count must be positive")

    empty = [row for row in map(json.loads, args.manifest) if row[-1] == 0]
    batch = empty[args.offset:args.offset + args.count]
    if len(batch) != args.count:
        parser.error(f"requested slice exceeds the {len(empty)} empty searches")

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
