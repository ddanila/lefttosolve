import OMAStatements.S_mo_431922

open OMA.S_mo_431922 Set MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  let r (x : ℝ) := abs (abs x - 1/2)
  let b (x : ℝ) := max 0 (1/4 - r x)
  let c := ∫ x in (-1:ℝ)..1, b x
  let f (x : ℝ) := c⁻¹ * b x
  have cb : Continuous b := by dsimp [b, r]; fun_prop
  have bn (x : ℝ) : 0 ≤ b x := le_max_left _ _
  have cp : 0 < c := by
    have pos : 0 < ∫ x in (3/8:ℝ)..(5/8:ℝ), b x := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (cb.intervalIntegrable _ _)
      · intro x hx
        have lo := hx.1
        have hi := hx.2
        apply lt_max_of_lt_right
        change 0 < 1/4 - abs (abs x - 1/2)
        rw [abs_of_pos (by linarith : 0 < x), sub_pos, abs_lt]
        constructor <;> linarith
      · norm_num
    exact pos.trans_le (intervalIntegral.integral_mono_interval (by norm_num) (by norm_num)
      (by norm_num) (Eventually.of_forall bn) (cb.intervalIntegrable _ _))
  have fd : Density f := by
    refine ⟨fun x _ => mul_nonneg (inv_nonneg.mpr cp.le) (bn x),
      (continuous_const.mul cb).intervalIntegrable _ _, ?_⟩
    change (∫ x in (-1:ℝ)..1, c⁻¹ * b x) = 1
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ cp.ne']
  have zeroMean (g : ℝ → ℝ) (even : ∀ x, g (-x) = g x) : mean g = 0 := by
    have e := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) (fun x => x * g x)
    simp only [neg_neg, even, neg_mul, intervalIntegral.integral_neg] at e
    unfold mean
    linarith
  have fe (x : ℝ) : f (-x) = f x := by simp [f,b,r]
  have fm := zeroMean f fe
  have sm (β : ℝ) : mean (step β f) = 0 := by
    apply zeroMean
    intro x
    simp [step, fm, fe, min_comm x (-x), max_comm x (-x)]
  let p (x : ℝ) := max 0 (r x - 1/4)
  have pc : Continuous p := by dsimp [p,r]; fun_prop
  have noLimit (β a : ℝ) (pa : 0 < p a) : ¬ WeakLimit β f a := by
    have z (n : ℕ) (x : ℝ) : p x * (step β)^[n] f x = 0 := by
      by_cases h : r x ≤ 1/4
      · rw [show p x = 0 from max_eq_left (sub_nonpos.mpr h), zero_mul]
      have e : (step β)^[n] f x = 0 := by
        induction n with
        | zero => change c⁻¹ * b x = 0; rw [show b x = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]
        | succ n ih => simp only [Function.iterate_succ_apply', step, ih, mul_zero]
      rw [e, mul_zero]
    intro h
    have lim := h p pc.continuousOn
    simp only [z, intervalIntegral.integral_zero] at lim
    exact pa.ne' (tendsto_nhds_unique lim tendsto_const_nhds)
  rintro (h|h|h|h)
  · simpa [fm, sm] using h (1/2) (by norm_num) (by norm_num) f fd
  · simpa [fm, sm] using h 2 (by norm_num) f fd
  · exact noLimit _ 0 (by norm_num [p,r]) (h (1/2) (by norm_num) (by norm_num) f fd)
  · exact noLimit _ 1 (by norm_num [p,r]) (h 2 (by norm_num) f fd)
