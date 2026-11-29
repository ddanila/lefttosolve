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

private def intervening {n : ℕ} (i j : Fin n) : List ℕ :=
  List.range' (min i.val j.val + 1) (max i.val j.val - min i.val j.val - 1)

private theorem mem_intervening {n : ℕ} (i j k : Fin n) :
    k.val ∈ intervening i j ↔ (i < k ∧ k < j ∨ j < k ∧ k < i) := by
  unfold intervening
  rw [List.mem_range'_1]
  change _ ↔ (i.val < k.val ∧ k.val < j.val ∨ j.val < k.val ∧ k.val < i.val)
  omega

private def seesBool {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Bool :=
  decide (i ≠ j) && (intervening i j).all fun a =>
    if ha : a < n then
      let k : Fin n := ⟨a, ha⟩
      decide ((h k : ℤ) * |(j : ℤ) - i| ≤
        (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|)
    else true

private theorem seesBool_iff {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    seesBool h i j = true ↔ Sees h i j := by
  unfold seesBool Sees
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro hall k hk
    have ht := hall k.val ((mem_intervening i j k).mpr hk)
    simpa [k.isLt] using ht
  · intro hall a hamem
    split
    · rename_i ha
      exact decide_eq_true (hall ⟨a, ha⟩ ((mem_intervening i j ⟨a, ha⟩).mp hamem))
    · rfl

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

private def findCompletion {n : ℕ} (minimum : Fin n → ℕ) :
    ℕ → ℕ → ℕ → (Fin n → ℕ) → Bool
  | 0, _, _, _ => true
  | remaining + 1, index, budget, h =>
    if hi : index < n then
      let i : Fin n := ⟨index, hi⟩
      (List.range (budget + 1)).any fun extra =>
        let next := Function.update h i (minimum i + extra)
        prefixDegreeGuard next (index + 1) &&
          findCompletion minimum remaining (index + 1) (budget - extra) next
    else false

/-- Search for a valid skyline with total excess above the per-position
minimum at most the supplied budget. -/
def findSkyline {n : ℕ} (minimum : Fin n → ℕ) (budget : ℕ) : Bool :=
  findCompletion minimum n 0 budget minimum

private theorem findCompletion_of_valid {n : ℕ} {minimum g : Fin n → ℕ}
    (hg : Valid g) (hmin : ∀ i, minimum i ≤ g i)
    (remaining index budget : ℕ) (h : Fin n → ℕ)
    (hlen : index + remaining = n)
    (heq : ∀ i : Fin n, i.val < index → h i = g i)
    (hbudget : (∑ i : Fin n, if index ≤ i.val then g i - minimum i else 0) ≤ budget) :
    findCompletion minimum remaining index budget h = true := by
  induction remaining generalizing index budget h with
  | zero => rfl
  | succ remaining ih =>
    have hi : index < n := by omega
    let i : Fin n := ⟨index, hi⟩
    let extra := g i - minimum i
    let next := Function.update h i (minimum i + extra)
    have hsplit :
        (∑ j : Fin n, if index ≤ j.val then g j - minimum j else 0) =
          extra + ∑ j : Fin n, if index + 1 ≤ j.val then g j - minimum j else 0 := by
      have hextra : (∑ j : Fin n, if j = i then g j - minimum j else 0) = extra := by
        simp [extra]
      rw [← hextra, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst j
        simp [i]
      · have hne : j.val ≠ index := fun he => hji (Fin.ext he)
        have hiff : index ≤ j.val ↔ index + 1 ≤ j.val := by omega
        simp [hji, hiff]
    have hnext : ∀ j : Fin n, j.val < index + 1 → next j = g j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [next, extra, Nat.add_sub_of_le (hmin i)]
      · have hlt : j.val < index := by
          have hne : j.val ≠ index := fun he => hji (Fin.ext he)
          omega
        simpa [next, Function.update_of_ne hji] using heq j hlt
    rw [hsplit] at hbudget
    unfold findCompletion
    rw [dif_pos hi]
    apply List.any_eq_true.mpr
    refine ⟨extra, List.mem_range.mpr (by omega), Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact prefixDegreeGuard_of_valid_completion (by omega) hg hnext
    · exact ih (index + 1) (budget - extra) next (by omega) hnext (by omega)

/-- The search returns true whenever any valid skyline fits the budget. -/
theorem findSkyline_of_valid {n : ℕ} {minimum g : Fin n → ℕ} {budget : ℕ}
    (hg : Valid g) (hmin : ∀ i, minimum i ≤ g i)
    (hbudget : (∑ i, (g i - minimum i)) ≤ budget) :
    findSkyline minimum budget = true := by
  apply findCompletion_of_valid hg hmin _ _ _ _ (by omega) (by simp)
  simpa using hbudget

end A401614
