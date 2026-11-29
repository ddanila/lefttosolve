"""Generate individually checked rows of the ordered ftu cone-pair table."""

import sys


def main(count):
    print("""import GroupedCutoff
import Mathlib.Tactic.FinCases

namespace A299898

set_option Elab.async false
set_option maxHeartbeats 0
""")
    for i in range(count):
        print(f"""private theorem row{i} :
    (cones.all fun b => checkGroupedPair (cones[{i}]'(by decide)) b) = true := by
  decide +kernel
""")
    if count == 98:
        print("""private theorem coneCount : cones.length = 98 := rfl

private theorem byIndex (i : Fin 98) :
    (cones.all fun b => checkGroupedPair (cones[i.val]'(by simpa only [coneCount] using i.isLt)) b) = true := by
  fin_cases i""")
        for i in range(count):
            print(f"  · exact row{i}")
        print("""
theorem all_grouped_pairs (a b : Cone) (ha : a ∈ cones) (hb : b ∈ cones) :
    checkGroupedPair a b = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact List.all_eq_true.mp (byIndex ⟨i, by simpa only [coneCount] using hi⟩) b hb

#print axioms all_grouped_pairs
""")
    print("end A299898")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 98)
