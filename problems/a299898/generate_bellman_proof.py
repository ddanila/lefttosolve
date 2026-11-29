"""Generate the kernel proof for all reduced cells, in batches of 16."""

from collections import Counter
import sys

from check import net
from generate_cone_hints import problem_cells


BATCH = 16


def main(archive, sample=None):
    _, cells, _ = problem_cells(net(archive))
    lengths = Counter(x for x, _, _ in cells)
    assert set(lengths) == set(range(-18, 19))
    print("""import CellCoverage
import Mathlib.Tactic.IntervalCases

namespace A299898

set_option Elab.async false
set_option maxHeartbeats 0
""")
    for x, length in sorted(lengths.items()):
        if sample is not None and int(sample) != x:
            continue
        batches = (length+BATCH-1) // BATCH
        tag = f"p{x+18}"
        for i in range(batches):
            print(f"""private theorem {tag}_{i} :
    checkPlaneList ({x}) (((cellsAtX ({x})).drop {i*BATCH}).take {BATCH}) = true := by
  decide +kernel
""")
        print(f"""private theorem {tag} : checkPlaneList ({x}) (cellsAtX ({x})) = true := by
  apply all_of_chunks _ _ {batches}
  · decide +kernel
  · intro i
    fin_cases i""")
        for i in range(batches):
            print(f"    · exact {tag}_{i}")
        print()
    if sample is None:
        print("""theorem planes_checked (x : ℤ) : checkPlaneList x (cellsAtX x) = true := by
  by_cases inside : -18 ≤ x ∧ x ≤ 18
  · obtain ⟨lo, hi⟩ := inside
    interval_cases x""")
        for x in sorted(lengths):
            print(f"    · exact p{x+18}")
        print("""  · rw [cellsAtX_outside x inside]
    rfl

theorem finite_bellman (pairs : PairsChecked) :
    ∀ v, ArchivedVertex v → ConeSmall v → BellmanAt (candidateDistance baseDistance) v :=
  finite_bellman_of_planes pairs (List.all_eq_true.mp cover_all_small) planes_checked

#print axioms finite_bellman
""")
    print("end A299898")


if __name__ == "__main__":
    main(*sys.argv[1:])
