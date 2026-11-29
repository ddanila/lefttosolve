import OMAStatements.S_oeis_a401614

open OMA.S_oeis_a401614

namespace A401614
open scoped Classical

/-- Visibility between two positions is determined by the prefix
containing both of them. -/
theorem sees_iff_of_eq_on_prefix {n prefixLength : ℕ} {h g : Fin n → ℕ}
    (heq : ∀ k : Fin n, k.val < prefixLength → h k = g k)
    {i j : Fin n} (hi : i.val < prefixLength) (hj : j.val < prefixLength) :
    Sees h i j ↔ Sees g i j := by
  unfold Sees
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro hk
  have hk' : k.val < prefixLength := by
    rcases hk with ⟨_, hkj⟩ | ⟨_, hki⟩
    · exact (show k.val < j.val from hkj).trans hj
    · exact (show k.val < i.val from hki).trans hi
  rw [heq i hi, heq j hj, heq k hk']

/-- Already visible neighbors in a prefix cannot exceed a valid height.
The number of positions outside the prefix bounds the remaining degree. -/
theorem prefix_degree_bounds {n : ℕ} {h : Fin n → ℕ} (hv : Valid h)
    (i : Fin n) (prefixLength : ℕ) (hle : prefixLength ≤ n) :
    let seen := (Finset.univ.filter fun j : Fin n => j.val < prefixLength ∧ Sees h i j).card
    seen ≤ h i ∧ h i ≤ seen + (n - prefixLength) := by
  classical
  let allSeen := Finset.univ.filter fun j : Fin n => Sees h i j
  let inPrefix := Finset.univ.filter fun j : Fin n => j.val < prefixLength
  have hall : allSeen.card = h i := by
    rw [← hv i, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hprefix : inPrefix.card = prefixLength := by
    let emb : Fin prefixLength ↪ Fin n := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
    have heq : inPrefix = Finset.univ.map emb := by
      ext j
      simp only [inPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      · rintro ⟨j, hj⟩
        rw [← hj]
        exact j.isLt
    simp [heq]
  have hseen : (Finset.univ.filter fun j : Fin n =>
      j.val < prefixLength ∧ Sees h i j) = allSeen ∩ inPrefix := by
    ext j
    simp [allSeen, inPrefix, and_comm]
  change _ ≤ h i ∧ h i ≤ _ + (n - prefixLength)
  rw [hseen, ← hall]
  constructor
  · exact Finset.card_le_card Finset.inter_subset_left
  · have hu := Finset.card_le_card (Finset.subset_univ (allSeen ∪ inPrefix))
    rw [Finset.card_univ, Fintype.card_fin] at hu
    have hcount := Finset.card_union_add_card_inter allSeen inPrefix
    omega

end A401614
