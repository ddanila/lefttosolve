import Mathlib

namespace MO300462

abbrev Vertex := Fin 7

def lengths : Vertex → ℕ := ![3, 3, 2, 3, 3, 2, 1]

def Allowed (i j : Vertex) : Prop := i ≤ j ∧ j.val < i.val + lengths i

theorem endpoints_mono : Monotone (fun i : Vertex => i.val + lengths i) := by
  decide

theorem allowed_subpaths {i j k : Vertex} (h : Allowed i j) (hik : i ≤ k) (hkj : k ≤ j) :
    Allowed i k ∧ Allowed k j :=
  ⟨⟨hik, (show k.val ≤ j.val from hkj).trans_lt h.2⟩, ⟨hkj, h.2.trans_le (endpoints_mono hik)⟩⟩

instance allowedDecidable (i j : Vertex) : Decidable (Allowed i j) := by
  unfold Allowed
  infer_instance

variable (K : Type*) [Field K]

abbrev Mat := Matrix Vertex Vertex K

def triangular : Subalgebra K (Mat K) where
  carrier := {A | ∀ i j, j < i → A i j = 0}
  zero_mem' := by simp
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne h.ne'
  add_mem' := by
    intro A B hA hB i j h
    simp [hA i j h, hB i j h]
  mul_mem' := by
    intro A B hA hB i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (h.trans_le hik), mul_zero]
  algebraMap_mem' := by
    intro c i j h
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h.ne']

abbrev Tri := triangular K

def vanishing : TwoSidedIdeal (Tri K) :=
  TwoSidedIdeal.mk'
    {A | ∀ i j, Allowed i j → A.val i j = 0}
    (by intro i j h; rfl)
    (by intro A B hA hB i j h; change A.val i j + B.val i j = 0; rw [hA i j h, hB i j h, add_zero])
    (by intro A hA i j h; change -A.val i j = 0; rw [hA i j h, neg_zero])
    (by
      intro A B hB i j h
      change (A.val * B.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i ≤ k
      · by_cases hkj : k ≤ j
        · rw [hB k j (allowed_subpaths h hik hkj).2, mul_zero]
        · rw [B.property k j (lt_of_not_ge hkj), mul_zero]
      · rw [A.property i k (lt_of_not_ge hik), zero_mul])
    (by
      intro A B hA i j h
      change (A.val * B.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i ≤ k
      · by_cases hkj : k ≤ j
        · rw [hA i k (allowed_subpaths h hik hkj).1, zero_mul]
        · rw [B.property k j (lt_of_not_ge hkj), mul_zero]
      · rw [A.property i k (lt_of_not_ge hik), zero_mul])

abbrev CounterexampleAlgebra := Tri K ⧸ (vanishing K).asIdeal

instance : Module.Finite K (Tri K) :=
  Module.Finite.of_injective (triangular K).val.toLinearMap Subtype.val_injective

instance : Module.Finite K (CounterexampleAlgebra K) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (vanishing K).asIdeal).toLinearMap
    (Ideal.Quotient.mkₐ_surjective K (vanishing K).asIdeal)

def unitMatrix (i j : Vertex) (h : i ≤ j) : Tri K :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    by_cases hai : a = i
    · subst a
      exact Matrix.single_apply_of_col_ne i i (hab.trans_le h).ne.symm 1
    · exact Matrix.single_apply_of_row_ne (fun he => hai he.symm) j b 1⟩

abbrev imageUnit (i j : Vertex) (h : i ≤ j) : CounterexampleAlgebra K :=
  Ideal.Quotient.mk _ (unitMatrix K i j h)

set_option backward.isDefEq.respectTransparency false in
theorem imageUnit_eq_zero_iff (i j : Vertex) (h : i ≤ j) :
    imageUnit K i j h = 0 ↔ ¬ Allowed i j := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, vanishing, TwoSidedIdeal.mem_mk']
  constructor
  · intro hz ha
    have := hz i j ha
    simp [unitMatrix] at this
  · intro hn a b hab
    by_cases hai : a = i
    · subst a
      have hbj : j ≠ b := fun he => hn (he.symm ▸ hab)
      exact Matrix.single_apply_of_col_ne i i hbj 1
    · exact Matrix.single_apply_of_row_ne (fun he => hai he.symm) j b 1

theorem imageUnit_mul (i j k : Vertex) (hij : i ≤ j) (hjk : j ≤ k) :
    imageUnit K i j hij * imageUnit K j k hjk = imageUnit K i k (hij.trans hjk) := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * Matrix.single j k 1 = Matrix.single i k 1
  rw [Matrix.single_mul_single_same, one_mul]

theorem imageUnit_mul_of_ne (i j k l : Vertex) (hij : i ≤ j) (hkl : k ≤ l) (hjk : j ≠ k) :
    imageUnit K i j hij * imageUnit K k l hkl = 0 := by
  rw [← map_mul, ← map_zero (Ideal.Quotient.mk (vanishing K).asIdeal)]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * Matrix.single k l 1 = 0
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hjc : j = c
  · subst c
    rw [Matrix.single_apply_of_row_ne (fun he => hjk he.symm) l b 1, mul_zero]
  · rw [Matrix.single_apply_of_col_ne i a hjc 1, zero_mul]

end MO300462
