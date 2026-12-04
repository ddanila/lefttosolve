import Algebra

namespace MO300462

variable (K : Type*) [Field K]

def band (n : ℕ) : Tri K :=
  ⟨Matrix.of fun i j => if j.val = i.val + n then 1 else 0, by
    intro i j h
    have hij : ¬ j.val = i.val + n := by
      have : j.val < i.val := h
      omega
    simp [hij]⟩

theorem band_apply (n : ℕ) (i j : Vertex) :
    (band K n).val i j = if j.val = i.val + n then 1 else 0 := rfl

theorem band_zero : band K 0 = 1 := by
  apply Subtype.ext
  change (band K 0).val = (1 : Mat K)
  ext i j
  rw [band_apply, Nat.add_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp
  · have h' : j.val ≠ i.val := fun hj => h (Fin.ext hj.symm)
    simp [h, h']

theorem band_mul (a b : ℕ) : band K a * band K b = band K (a + b) := by
  apply Subtype.ext
  change (band K a).val * (band K b).val = (band K (a + b)).val
  ext i j
  rw [Matrix.mul_apply, band_apply]
  by_cases hij : j.val = i.val + (a + b)
  · let k : Vertex := ⟨i.val + a, by have := j.isLt; omega⟩
    rw [if_pos hij, Finset.sum_eq_single k]
    · have hkj : j.val = k.val + b := by dsimp [k]; omega
      simp [band_apply, k, hkj]
    · intro l _ hl
      have hil : l.val ≠ i.val + a := fun e => hl (Fin.ext e)
      rw [band_apply, if_neg hil, zero_mul]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    rw [band_apply, band_apply]
    by_cases hik : k.val = i.val + a
    · have hkj : j.val ≠ k.val + b := by omega
      simp [hkj]
    · simp [hik]

abbrev toQuotient : Tri K →ₐ[K] CounterexampleAlgebra K :=
  Ideal.Quotient.mkₐ K (vanishing K).asIdeal

abbrev arrowSum : CounterexampleAlgebra K := toQuotient K (band K 1)

theorem arrowSum_pow (n : ℕ) : arrowSum K ^ n = toQuotient K (band K n) := by
  induction n with
  | zero => simp [band_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← map_mul, band_mul]

theorem arrowSum_cube : arrowSum K ^ 3 = 0 := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal]
  have hw : (band K 3) ∈ vanishing K ↔
      ∀ i j, Allowed i j → (band K 3).val i j = 0 := by
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  apply hw.mpr
  intro i j h
  have bound : ∀ i : Vertex, lengths i ≤ 3 := by decide
  have hij : j.val ≠ i.val + 3 := by
    have hl := bound i
    have ha := h.2
    omega
  simp [band_apply, hij]

theorem vertex_arrow_path (i j : Vertex) (n : ℕ) (h : j.val = i.val + n) :
    vertexUnit K i * arrowSum K ^ n * vertexUnit K j =
      imageUnit K i j (show i ≤ j from by change i.val ≤ j.val; omega) := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk]
  change Ideal.Quotient.mk _ (unitMatrix K i i le_rfl) *
    Ideal.Quotient.mk _ (band K n) * Ideal.Quotient.mk _ (unitMatrix K j j le_rfl) = _
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i i (1 : K) * (band K n).val * Matrix.single j j 1 =
    Matrix.single i j 1
  rw [Matrix.single_mul_mul_single, band_apply, if_pos h, one_mul, one_mul]

theorem vertex_arrow_zero (i j : Vertex) (n : ℕ) (h : j.val ≠ i.val + n) :
    vertexUnit K i * arrowSum K ^ n * vertexUnit K j = 0 := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk]
  change Ideal.Quotient.mk _ (unitMatrix K i i le_rfl) *
    Ideal.Quotient.mk _ (band K n) * Ideal.Quotient.mk _ (unitMatrix K j j le_rfl) = _
  rw [← map_mul, ← map_mul, ← map_zero (Ideal.Quotient.mk (vanishing K).asIdeal)]
  congr 1
  apply Subtype.ext
  change Matrix.single i i (1 : K) * (band K n).val * Matrix.single j j 1 = 0
  rw [Matrix.single_mul_mul_single, band_apply, if_neg h, mul_zero, zero_mul, Matrix.single_zero]

section RightModule

variable {M : Type*} [AddCommGroup M] [Module (CounterexampleAlgebra K)ᵐᵒᵖ M]

theorem arrow_smul_cube (x : M) :
    MulOpposite.op (arrowSum K) •
      (MulOpposite.op (arrowSum K) • (MulOpposite.op (arrowSum K) • x)) = 0 := by
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
  change MulOpposite.op (arrowSum K * (arrowSum K * arrowSum K)) • x = 0
  have h : arrowSum K * (arrowSum K * arrowSum K) = arrowSum K ^ 3 := by
    rw [pow_succ', pow_two]
  rw [h, arrowSum_cube, MulOpposite.op_zero, zero_smul]

theorem vertex_after_arrow (x : M) (i j : Vertex) (n : ℕ)
    (hx : MulOpposite.op (vertexUnit K i) • x = x) :
    MulOpposite.op (vertexUnit K j) • (MulOpposite.op (arrowSum K ^ n) • x) =
      MulOpposite.op (vertexUnit K i * arrowSum K ^ n * vertexUnit K j) • x := by
  rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, hx]

theorem vertex_after_arrow_of_ne (x : M) (i j : Vertex) (n : ℕ)
    (hx : MulOpposite.op (vertexUnit K i) • x = x) (h : j.val ≠ i.val + n) :
    MulOpposite.op (vertexUnit K j) • (MulOpposite.op (arrowSum K ^ n) • x) = 0 := by
  rw [vertex_after_arrow K x i j n hx, vertex_arrow_zero K i j n h,
    MulOpposite.op_zero, zero_smul]

variable {N : Type*} [AddCommGroup N] [Module (CounterexampleAlgebra K)ᵐᵒᵖ N]
variable [Module K M] [Module K N]
variable [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ M]
variable [IsScalarTower K (CounterexampleAlgebra K)ᵐᵒᵖ N]

theorem map_right_action (f : M →ₗ[K] N)
    (hv : ∀ i : Vertex, ∀ x : M,
      f (MulOpposite.op (vertexUnit K i) • x) = MulOpposite.op (vertexUnit K i) • f x)
    (ha : ∀ x : M, f (MulOpposite.op (arrowSum K) • x) = MulOpposite.op (arrowSum K) • f x)
    (a : CounterexampleAlgebra K) (x : M) :
    f (MulOpposite.op a • x) = MulOpposite.op a • f x := by
  have hp (n : ℕ) (y : M) :
      f (MulOpposite.op (arrowSum K ^ n) • y) = MulOpposite.op (arrowSum K ^ n) • f y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MulOpposite.op_mul, mul_smul, mul_smul, ha, ih]
  have hpath (i j : Vertex) (y : M) :
      f (MulOpposite.op (pathOrZero K i j) • y) = MulOpposite.op (pathOrZero K i j) • f y := by
    by_cases h : Allowed i j
    · have hlen : j.val = i.val + (j.val - i.val) := by
        have hle : i.val ≤ j.val := h.1
        omega
      rw [pathOrZero, dif_pos h, ← vertex_arrow_path K i j _ hlen]
      simp only [MulOpposite.op_mul, mul_smul, hv, hp]
    · simp [pathOrZero, h]
  obtain ⟨c, rfl⟩ := path_expansion K a
  simp only [Finset.op_sum, Finset.sum_smul, MulOpposite.op_smul, smul_assoc, map_sum,
    map_smul, hpath]

end RightModule

end MO300462
