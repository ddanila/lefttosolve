import OMAStatements.S_oeis_a398490

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

def radius : ℕ := 20119349125

/-- Once the upper bound is proved, the exact witness refutes the merged statement. -/
theorem disproof_of_bounds (witness : Inscribable radius 153)
    (upper : ∀ k, Inscribable radius k → k ≤ 153) :
    ¬ (type_of% @OMA.S_oeis_a398490.main) := by
  have hb : BddAbove {k | Inscribable radius k} := ⟨153, fun _ hk => upper _ hk⟩
  have hmax : a radius = 153 :=
    le_antisymm (csSup_le ⟨153, witness⟩ fun _ hk => upper _ hk) (le_csSup hb witness)
  intro h
  have he := h radius (by decide)
  rw [hmax] at he
  exact (by decide : ¬ Even (153 : ℕ)) he

/-- The four chord rotations have product −1 after their multiplicities. -/
theorem gaussian_product :
    (⟨889245, 3772⟩ : GaussianInt)^50 *
      (⟨4022352543, 110491576⟩ : GaussianInt)^39 *
      (⟨1183234076, 24665043⟩ : GaussianInt)^45 *
      (⟨20095739244, 974409283⟩ : GaussianInt)^19 =
    -(⟨889253^50 * 4023869825^39 * 1183491125^45 * 20119349125^19, 0⟩ :
      GaussianInt) := by
  decide +kernel

/-- The positive argument from primitive Pythagorean data has the required sine and cosine. -/
theorem arctan_rotation (x y r : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hn : x ^ 2 + y ^ 2 = r ^ 2) :
    Real.cos (Real.arctan (y / x)) = x / r ∧
      Real.sin (Real.arctan (y / x)) = y / r := by
  have hs : Real.sqrt (1 + (y / x)^2) = r / x := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    nlinarith
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  constructor <;> field_simp

private noncomputable def angle1 : ℝ := Real.arctan (3772 / 889245)
private noncomputable def angle2 : ℝ := Real.arctan (110491576 / 4022352543)
private noncomputable def angle3 : ℝ := Real.arctan (24665043 / 1183234076)
private noncomputable def angle4 : ℝ := Real.arctan (974409283 / 20095739244)

private noncomputable def rotation (x y r : ℤ) : ℂ :=
  GaussianInt.toComplex ⟨x, y⟩ / (r : ℂ)

private theorem exp_of_arctan (x y r : ℤ) (hx : 0 < x) (hr : 0 < r)
    (hn : x ^ 2 + y ^ 2 = r ^ 2) :
    Complex.exp ((Real.arctan ((y : ℝ) / (x : ℝ)) : ℂ) * Complex.I) =
      rotation x y r := by
  obtain ⟨hc, hs⟩ := arctan_rotation x y r (by exact_mod_cast hx) (by exact_mod_cast hr)
    (by exact_mod_cast hn)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, rotation,
    GaussianInt.toComplex_def']
  push_cast
  ring

private theorem normalized_product :
    rotation 889245 3772 889253 ^ 50 *
      rotation 4022352543 110491576 4023869825 ^ 39 *
      rotation 1183234076 24665043 1183491125 ^ 45 *
      rotation 20095739244 974409283 20119349125 ^ 19 = -1 := by
  have hp := congrArg GaussianInt.toComplex gaussian_product
  simp only [map_mul, map_pow, map_neg] at hp
  unfold rotation
  norm_num only [Int.cast_ofNat] at *
  simp only [div_pow]
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hp]
  change -(GaussianInt.toComplex ⟨_, 0⟩) / _ = _
  rw [GaussianInt.toComplex_def']
  push_cast
  simp only [zero_mul, add_zero]
  norm_num

private theorem angle_sum : 50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4 = π := by
  let total := 50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4
  have he : Complex.exp ((total : ℂ) * Complex.I) = -1 := by
    change Complex.exp (((50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4 : ℝ) : ℂ) *
      Complex.I) = -1
    push_cast
    simp only [add_mul, mul_assoc, Complex.exp_add]
    norm_cast
    rw [show (50 : ℂ) = (50 : ℕ) by norm_num, show (39 : ℂ) = (39 : ℕ) by norm_num,
      show (45 : ℂ) = (45 : ℕ) by norm_num, show (19 : ℂ) = (19 : ℕ) by norm_num]
    simp only [Complex.exp_nat_mul]
    dsimp [angle1, angle2, angle3, angle4]
    have e1 := exp_of_arctan 889245 3772 889253 (by decide) (by decide) (by decide)
    have e2 := exp_of_arctan 4022352543 110491576 4023869825 (by decide) (by decide) (by decide)
    have e3 := exp_of_arctan 1183234076 24665043 1183491125 (by decide) (by decide) (by decide)
    have e4 := exp_of_arctan 20095739244 974409283 20119349125 (by decide) (by decide) (by decide)
    norm_num only [Int.cast_ofNat] at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simpa [mul_assoc] using normalized_product
  have angle_bound (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
      (hn : x^2 + y^2 = r^2) :
      0 < Real.arctan (y / x) ∧ 2 / π * Real.arctan (y / x) ≤ y / r := by
    have h := Real.arctan_pos.mpr (div_pos hy hx)
    exact ⟨h, (Real.mul_le_sin h.le (Real.arctan_lt_pi_div_two _).le).trans_eq
      (arctan_rotation x y r hx hr hn).2⟩
  obtain ⟨ha, hA⟩ := angle_bound 889245 3772 889253 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hb, hB⟩ := angle_bound 4022352543 110491576 4023869825 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hc, hC⟩ := angle_bound 1183234076 24665043 1183491125 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hd, hD⟩ := angle_bound 20095739244 974409283 20119349125 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hlo : 0 < total := by dsimp [total, angle1, angle2, angle3, angle4]; linarith
  have hhi : total < 3 * π := by
    have ht : 2 / π * total < 6 := by
      dsimp [total, angle1, angle2, angle3, angle4]
      linarith [show (50 : ℝ) * (3772 / 889253) + 39 * (110491576 / 4023869825) +
        45 * (24665043 / 1183491125) + 19 * (974409283 / 20119349125) < 6 by norm_num]
    have hu := (div_lt_iff₀ Real.pi_pos).1 (show 2 * total / π < 6 by
      simpa [div_mul_eq_mul_div] using ht)
    linarith
  rw [← Complex.exp_pi_mul_I] at he
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hreal : total = π + (z : ℝ) * (2 * π) := by
    simpa using congrArg Complex.im hz
  have hz0 : z = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hzneg | hzpos
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 2 * π by positivity)
      linarith
    · have hz' : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
      have hm := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 2 * π by positivity)
      linarith
  simpa [hz0] using hreal

private def fourBlocks {α : Type} (u v w z : α) : Fin 153 → α :=
  Fin.append (fun _ : Fin 50 => u)
    (Fin.append (fun _ : Fin 39 => v)
      (Fin.append (fun _ : Fin 45 => w) (fun _ : Fin 19 => z)))

private theorem fourBlocks_all {α : Type} {p : α → Prop} {u v w z : α}
    (hu : p u) (hv : p v) (hw : p w) (hz : p z) :
    ∀ i, p (fourBlocks u v w z i) := by
  unfold fourBlocks
  intro i
  refine Fin.addCases (m := 50) (n := 103) ?_
      (Fin.addCases (m := 39) (n := 64) ?_ (Fin.addCases (m := 45) (n := 19) ?_ ?_)) i
  · intro j; simpa using hu
  · intro j; simpa using hv
  · intro j; simpa using hw
  · intro j; simpa using hz

private theorem sum_append {m n : ℕ} (f : Fin m → ℝ) (g : Fin n → ℝ) :
    (∑ i, Fin.append f g i) = (∑ i, f i) + ∑ i, g i := by
  rw [Fin.sum_univ_add]
  simp

theorem polygon_153 : Inscribable radius 153 := by
  refine ⟨by decide, fourBlocks 170683000 1104915760 838611462 1948818566,
    fourBlocks (2 * angle1) (2 * angle2) (2 * angle3) (2 * angle4), ?_, ?_, ?_, ?_⟩
  · apply fourBlocks_all <;> decide
  · apply fourBlocks_all <;> apply mul_pos (by norm_num) <;>
      apply Real.arctan_pos.mpr <;> norm_num
  · have h1 := sum_append (fun _ : Fin 50 => 2 * angle1)
        (Fin.append (fun _ : Fin 39 => 2 * angle2)
          (Fin.append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4)))
    have h2 := sum_append (fun _ : Fin 39 => 2 * angle2)
        (Fin.append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4))
    have h3 := sum_append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4)
    calc
      _ = _ := h1
      _ = _ := congrArg (fun t : ℝ => (∑ _ : Fin 50, 2 * angle1) + t) h2
      _ = _ := congrArg (fun t : ℝ => (∑ _ : Fin 50, 2 * angle1) + ((∑ _ : Fin 39, 2 * angle2) + t)) h3
      _ = _ := by
        simp [nsmul_eq_mul]
        linarith [angle_sum]
  · intro i
    unfold fourBlocks
    refine Fin.addCases (m := 50) (n := 103) ?_
      (Fin.addCases (m := 39) (n := 64) ?_ (Fin.addCases (m := 45) (n := 19) ?_ ?_)) i
    all_goals
      intro j
      simp [angle1, angle2, angle3, angle4, radius]
    · rw [(arctan_rotation 889245 3772 889253 (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 4022352543 110491576 4023869825
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 1183234076 24665043 1183491125
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 20095739244 974409283 20119349125
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num

end A398490
