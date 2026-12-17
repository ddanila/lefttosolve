import Mathlib
open Finset
namespace PathCollision

-- The two definitions below follow the private definitions in upstream
-- reductions/mo-385398.R1.lean, lines 173–180.
def intDiff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : ℤ :=
  ((σ k : ℕ) : ℤ) + 1 -
    if h : (k : ℕ) = 0 then 0 else ((σ ⟨k - 1, by omega⟩ : ℕ) : ℤ) + 1

/-- The signed Vandermonde sum at the consecutive integers 1 through n. -/
def integerSum (n : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
    ∏ i : Fin n, ∏ j ∈ Ioi i, (intDiff σ j - intDiff σ i)

lemma telescope (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    ∑ i, intDiff σ i = ((σ (Fin.last n) : ℕ) : ℤ) + 1 := by
  rw [Fin.sum_univ_succ]
  have e (i : Fin n) : intDiff σ i.succ =
      ((σ i.succ : ℕ) : ℤ) + 1 - (((σ i.castSucc : ℕ) : ℤ) + 1) := by
    simp [intDiff, Fin.castSucc]; rfl
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  have h := Fin.sum_univ_castSucc (fun i => ((σ i : ℕ) : ℤ) + 1)
  rw [Fin.sum_univ_succ] at h
  have z : intDiff σ 0 = ((σ 0 : ℕ) : ℤ) + 1 := by simp [intDiff]
  rw [z]
  omega

lemma collision (n : ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (h : ¬ (n+2 : ℤ) ∣ 2 * (((σ (Fin.last n) : ℕ) : ℤ) + 1)) :
    ∃ i j, i < j ∧ (n+2 : ℤ) ∣ intDiff σ j - intDiff σ i := by
  let f (i : Fin (n+1)) : ZMod (n+2) := intDiff σ i
  have nz (i) : f i ≠ 0 := by
    unfold f
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have e : intDiff σ i ≠ 0 ∧ -(n+2 : ℤ) < intDiff σ i ∧ intDiff σ i < (n+2 : ℤ) := by
      unfold intDiff
      split
      · omega
      next hi =>
        have ne : σ i ≠ σ ⟨i.val-1, by omega⟩ :=
          σ.injective.ne (by intro eq; have := congrArg Fin.val eq; simp at this; omega)
        omega
    rintro ⟨k,hk⟩
    rcases lt_trichotomy k 0 with l|l|l
    · nlinarith
    · simp [l] at hk; exact e.1 hk
    · nlinarith
  by_contra! bad
  have inj : Function.Injective f := by
    have lt (i j) (ij : i < j) : f i ≠ f j := by
      intro eq
      apply bad i j ij
      have z : ((intDiff σ j - intDiff σ i : ℤ) : ZMod (n+2)) = 0 := by
        rw [Int.cast_sub]; exact sub_eq_zero.mpr eq.symm
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => lt _ _ h e.symm) (le_of_not_gt fun h => lt _ _ h e)
  have ex : (univ.image f) = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      simp [nz]
    · simp [card_image_of_injective _ inj, ZMod.card]
  have sum : ∑ i, f i = ∑ x : ZMod (n+2), x := by
    calc
      _ = ∑ x ∈ univ.image f, x := (sum_image (f := id) inj.injOn).symm
      _ = _ := by rw [ex]; simp
  have neg := Equiv.sum_comp (Equiv.neg (ZMod (n+2))) id
  change (∑ x : ZMod (n+2), -x) = ∑ x : ZMod (n+2), x at neg
  rw [Finset.sum_neg_distrib, ← sum] at neg
  have z : ((2 * (((σ (Fin.last n) : ℕ) : ℤ) + 1) : ℤ) : ZMod (n+2)) = 0 := by
    rw [← telescope n σ, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, two_mul]
    exact eq_neg_iff_add_eq_zero.mp neg.symm
  exact h (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)

theorem even_dimension (n : ℕ) (hn : Even (n+1)) :
    (n+2 : ℤ) ∣ integerSum (n+1) := by
  apply Finset.dvd_sum
  intro σ _
  have avoid : ¬ (n+2 : ℤ) ∣ 2 * (((σ (Fin.last n) : ℕ) : ℤ) + 1) := by
    obtain ⟨m,hm⟩ := hn
    rintro ⟨k,hk⟩
    rcases lt_trichotomy k 1 with h|h|h
    · nlinarith [Nat.zero_le (σ (Fin.last n)).val]
    · rw [h, mul_one] at hk; omega
    · nlinarith [(σ (Fin.last n)).isLt]
  obtain ⟨i,j,hij,div⟩ := collision n σ avoid
  apply dvd_mul_of_dvd_right
  exact (div.trans (dvd_prod_of_mem (fun t => intDiff σ t - intDiff σ i)
    (mem_Ioi.mpr hij))).trans (dvd_prod_of_mem
      (fun t => ∏ u ∈ Ioi t, (intDiff σ u - intDiff σ t)) (mem_univ i))

#print axioms even_dimension
end PathCollision
