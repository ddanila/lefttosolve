"""Replay the bound of @xiaopengu114-lang on two A088072 steps.

The only input left as a hypothesis is ClassicalABC. No external build
script is needed. The generated Lean file contains the source credits.
"""

import hashlib
import sys
from pathlib import Path


def read(path, expected):
    data = Path(path).read_bytes()
    if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != expected:
        raise ValueError(f"unexpected file revision for {path}")
    return data.decode().replace("\r\n", "\n")


def generate(source, reduction):
    ext = read(source, "3bc4c654208f60aa9d61a41172ffc48ce22f1d6c")
    site = read(reduction, "51f934acc2b2d001929eee4939c62852d9390d27")
    # Keep the imports, credits, and the two portions supplying the
    # numerical bound. The square-interval theorem is unrelated to H3 and H4.
    prefix = ext.split("namespace OMA.S_oeis_a117896")[0]
    estimates = ext[ext.index("def rad ("):ext.index("/- Two elementary lemmas")]
    bound = ext[ext.index("theorem pow_gap "):ext.index("theorem sandwiches ")]
    print(prefix)
    print("/- Exponent spacing from @perturbedmuffin, OMA PR 135429. -/")
    print("namespace GapProof")
    print(estimates)
    print(bound)
    print("end GapProof\nnamespace OMA.R_oeis_a088072_R1")
    for label in ("H3", "H4"):
        start = "def " + label + " : Prop :="
        print(start + site.split(start)[1].split("\n\n")[0])
    print("""
open GapProof

theorem upper_square (h : ABCInput) : H3 := by
  obtain ⟨C,hC⟩ := integerABC h
  refine (Set.finite_Iic (cutoff C)).subset ?_
  rintro n ⟨a,b,e,ha,hb,_,_,he,_,hx,hy⟩
  exact neighbors hC ha hb he Nat.prime_two hx hy

theorem odd_neighbors (h : ABCInput) : H4 := by
  obtain ⟨C,hC⟩ := integerABC h
  refine (Set.finite_Iic (cutoff C)).subset ?_
  rintro n ⟨a,b,e,f,ha,hb,_,_,he,hf,_,_,_,hx,hy⟩
  exact neighbors hC ha hb he hf hx hy

#print axioms upper_square
#print axioms odd_neighbors
end OMA.R_oeis_a088072_R1
""")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: check_bound.py Gaps.lean oeis-a088072.R1.lean")
    generate(*sys.argv[1:])
