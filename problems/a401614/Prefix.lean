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

private def seesDecidable {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Decidable (Sees h i j) := by
  unfold Sees
  infer_instance

private def seesBool {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Bool :=
  @decide (Sees h i j) (seesDecidable h i j)

private theorem seesBool_iff {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    seesBool h i j = true ↔ Sees h i j := by
  unfold seesBool
  exact @decide_eq_true_iff (Sees h i j) (seesDecidable h i j)

private def seenInPrefix {n : ℕ} (h : Fin n → ℕ) (length : ℕ) (i : Fin n) : ℕ :=
  (List.finRange n).countP fun j => decide (j.val < length) && seesBool h i j

/-- Check that each placed rooftop can still meet its required degree. -/
def prefixDegreeGuard {n : ℕ} (h : Fin n → ℕ) (length : ℕ) : Bool :=
  (List.finRange n).all fun i =>
    if i.val < length then
      let seen := seenInPrefix h length i
      decide (seen ≤ h i ∧ h i ≤ seen + (n - length))
    else true

private theorem seenInPrefix_eq_card {n : ℕ} (h : Fin n → ℕ) (length : ℕ)
    (i : Fin n) :
    seenInPrefix h length i =
      (Finset.univ.filter fun j : Fin n => j.val < length ∧ Sees h i j).card := by
  classical
  have heq : (Finset.univ.filter fun j : Fin n => j.val < length ∧ Sees h i j) =
      ((List.finRange n).filter fun j => decide (j.val < length) && seesBool h i j).toFinset := by
    ext j
    simp [seesBool_iff]
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  simp only [seenInPrefix, List.countP_eq_length_filter]

/-- Every prefix admitting a valid completion passes the degree guard. -/
theorem prefixDegreeGuard_of_valid_completion {n length : ℕ} {h g : Fin n → ℕ}
    (hle : length ≤ n) (hg : Valid g)
    (heq : ∀ i : Fin n, i.val < length → h i = g i) :
    prefixDegreeGuard h length = true := by
  unfold prefixDegreeGuard
  apply List.all_eq_true.mpr
  intro i _
  split
  · rename_i hi
    apply decide_eq_true
    have hseen : seenInPrefix h length i = seenInPrefix g length i := by
      rw [seenInPrefix_eq_card, seenInPrefix_eq_card]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hj => sees_iff_of_eq_on_prefix heq hi hj
    rw [hseen, heq i hi, seenInPrefix_eq_card]
    exact prefix_degree_bounds hg i length hle
  · rfl

end A401614
