import Mathlib

/-!
Comparison for OEIS A002071 as corrected in PR 399733.
The input for completeness is Ross, Minimal Repair of Largest Prime Factors in
Short Blocks, §9 (C1), doi:10.5281/zenodo.24807960. The archive is
doi:10.5281/zenodo.24830864. The table and its arithmetic checks are explicit
inputs. The local argument verifies the transfer to the 17 requested values.
-/

namespace A002071

def smoothPairs (bound : ℕ) : Set ℕ :=
  {x | 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x * (x + 1) → p ≤ bound}

def counts : Fin 17 → ℕ :=
  ![4839, 6040, 7441, 9179, 11134, 13374, 16167, 19507, 23367,
    27949, 33233, 39283, 46166, 54150, 63428, 74007, 86125]

def cutoffs : Fin 17 → ℕ :=
  ![71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]

def L (q : ℕ) : Set ℕ := {x | x * (x + 1) ∈ Nat.smoothNumbers (q + 1)}

theorem exactPairs (q : ℕ) : smoothPairs q = L q := by
  ext x
  constructor
  · intro hx
    exact Nat.mem_smoothNumbers'.mpr (fun p hp hd => Nat.lt_succ_iff.mpr (hx.2 p hp hd))
  · intro hx
    have hu : x * (x + 1) ∈ Nat.smoothNumbers (q + 1) := hx
    have nz := Nat.ne_zero_of_mem_smoothNumbers hu
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul nz),
      fun p hp hd => Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp hu p hp hd)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem indices (i : Fin 17) :
    Nat.nth Nat.Prime (19 + i.val) = cutoffs i ∧ cutoffs i ≤ 151 := by
  have hc : 19 + i.val = Nat.count Nat.Prime (cutoffs i) := by
    fin_cases i <;> decide
  have hp : (cutoffs i).Prime := by fin_cases i <;> decide
  rw [hc, Nat.nth_count hp]
  exact ⟨rfl, by fin_cases i <;> decide⟩

theorem read_table (T : Finset ℕ)
    (ross : (L 151).ncard = 86125)
    (size : T.card = 86125)
    (valid : ∀ x ∈ T, x ∈ L 151)
    (rows : ∀ i : Fin 17, {x | x ∈ T ∧ x ∈ L (cutoffs i)}.ncard = counts i) :
    ∀ i : Fin 17, (smoothPairs (Nat.nth Nat.Prime (19 + i.val))).ncard = counts i := by
  have table : (↑T : Set ℕ) = L 151 := by
    refine Set.eq_of_subset_of_ncard_le (fun x hx => valid x hx) ?_ ?_
    · simpa only [Set.ncard_coe_finset, size] using ross.le
    · exact Set.finite_of_ncard_pos (by rw [ross]; decide)
  intro i
  obtain ⟨hi, le⟩ := indices i
  have filt : {x | x ∈ T ∧ x ∈ L (cutoffs i)} = L (cutoffs i) := by
    ext x
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    change x ∈ (↑T : Set ℕ)
    rw [table]
    exact Nat.mem_smoothNumbers'.mpr fun p hp hd =>
      lt_of_lt_of_le (Nat.mem_smoothNumbers'.mp h p hp hd) (Nat.succ_le_succ le)
  rw [hi, exactPairs, ← filt]
  exact rows i

end A002071

#print axioms A002071.exactPairs
#print axioms A002071.indices
#print axioms A002071.read_table
