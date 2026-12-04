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

theorem mem_vanishing_iff (A : Tri K) :
    A ∈ vanishing K ↔ ∀ i j, Allowed i j → A.val i j = 0 := by
  change A ∈ TwoSidedIdeal.mk' {B : Tri K | ∀ i j, Allowed i j → B.val i j = 0}
    _ _ _ _ _ ↔ _
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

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

theorem imageUnit_eq_zero_iff (i j : Vertex) (h : i ≤ j) :
    imageUnit K i j h = 0 ↔ ¬ Allowed i j := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_vanishing_iff]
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

abbrev vertexUnit (i : Vertex) : CounterexampleAlgebra K := imageUnit K i i le_rfl

theorem vertexUnit_mul_self (i : Vertex) : vertexUnit K i * vertexUnit K i = vertexUnit K i :=
  imageUnit_mul K i i i le_rfl le_rfl

theorem vertexUnit_mul_of_ne {i j : Vertex} (h : i ≠ j) :
    vertexUnit K i * vertexUnit K j = 0 :=
  imageUnit_mul_of_ne K i i j j le_rfl le_rfl h

theorem sum_vertexUnit : ∑ i : Vertex, vertexUnit K i = 1 := by
  change (∑ i : Vertex, Ideal.Quotient.mk (vanishing K).asIdeal (unitMatrix K i i le_rfl)) = 1
  rw [← map_sum, ← map_one (Ideal.Quotient.mk (vanishing K).asIdeal)]
  congr 1
  apply Subtype.ext
  change (∑ i : Vertex, Matrix.single i i (1 : K)) = 1
  exact Matrix.sum_single_one

def unitOrZero (i j : Vertex) : Tri K :=
  if h : i ≤ j then unitMatrix K i j h else 0

def pathOrZero (i j : Vertex) : CounterexampleAlgebra K :=
  if h : Allowed i j then imageUnit K i j h.1 else 0

theorem quotient_unitOrZero (i j : Vertex) :
    Ideal.Quotient.mkₐ K (vanishing K).asIdeal (unitOrZero K i j) = pathOrZero K i j := by
  by_cases h : i ≤ j
  · by_cases ha : Allowed i j
    · simp [unitOrZero, pathOrZero, h, ha, Ideal.Quotient.mkₐ_eq_mk]
    · simp only [unitOrZero, pathOrZero, h, ha, dif_pos, Ideal.Quotient.mkₐ_eq_mk]
      exact (imageUnit_eq_zero_iff K i j h).2 ha
  · have ha : ¬ Allowed i j := fun ha => h ha.1
    simp [unitOrZero, pathOrZero, h, ha]

theorem triangular_expansion (A : Tri K) :
    A = ∑ i : Vertex, ∑ j : Vertex, A.val i j • unitOrZero K i j := by
  apply Subtype.ext
  change (triangular K).val A =
    (triangular K).val (∑ i : Vertex, ∑ j : Vertex, A.val i j • unitOrZero K i j)
  simp only [map_sum, map_smul]
  conv_lhs =>
    change A.val
    rw [Matrix.matrix_eq_sum_single A.val]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j
  · change Matrix.single i j (A.val i j) = A.val i j • (unitOrZero K i j).val
    rw [unitOrZero, dif_pos h]
    change Matrix.single i j (A.val i j) = A.val i j • Matrix.single i j 1
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  · have hz := A.property i j (lt_of_not_ge h)
    simp [hz]

theorem path_expansion (a : CounterexampleAlgebra K) :
    ∃ c : Vertex → Vertex → K,
      a = ∑ i : Vertex, ∑ j : Vertex, c i j • pathOrZero K i j := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (vanishing K).asIdeal a
  refine ⟨A.val, ?_⟩
  conv_lhs => rw [triangular_expansion K A]
  simp only [map_sum, map_smul, quotient_unitOrZero]

section RightModule

variable {M : Type*} [AddCommGroup M] [Module (CounterexampleAlgebra K)ᵐᵒᵖ M]

theorem sum_vertex_smul (x : M) :
    (∑ i : Vertex, MulOpposite.op (vertexUnit K i) • x) = x := by
  rw [← Finset.sum_smul, ← Finset.op_sum, sum_vertexUnit, MulOpposite.op_one, one_smul]

theorem vertex_smul_project (x : M) (i : Vertex) :
    MulOpposite.op (vertexUnit K i) • (MulOpposite.op (vertexUnit K i) • x) =
      MulOpposite.op (vertexUnit K i) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, vertexUnit_mul_self]

theorem vertex_smul_orthogonal (x : M) {i j : Vertex} (h : i ≠ j) :
    MulOpposite.op (vertexUnit K j) • (MulOpposite.op (vertexUnit K i) • x) = 0 := by
  rw [← mul_smul, ← MulOpposite.op_mul, vertexUnit_mul_of_ne K h, MulOpposite.op_zero, zero_smul]

theorem path_smul_target (x : M) {i j : Vertex} (h : i ≤ j) :
    MulOpposite.op (vertexUnit K j) • (MulOpposite.op (imageUnit K i j h) • x) =
      MulOpposite.op (imageUnit K i j h) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, imageUnit_mul]

theorem path_smul_source (x : M) {i j : Vertex} (h : i ≤ j) :
    MulOpposite.op (imageUnit K i j h) • (MulOpposite.op (vertexUnit K i) • x) =
      MulOpposite.op (imageUnit K i j h) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, imageUnit_mul]

end RightModule

end MO300462
