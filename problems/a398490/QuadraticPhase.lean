import OMAStatements.S_oeis_a398490

namespace A398490

open scoped Real

/-- Embed the quadratic integer order using the positive square root of d. -/
noncomputable def quadraticEmbedding (d : ℕ) : Zsqrtd (-(d : ℤ)) →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt (d : ℝ) : ℂ) * Complex.I, by
    have h : ((Real.sqrt (d : ℝ) : ℂ)^2) = d := by
      exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
    rw [← pow_two, mul_pow, h, Complex.I_sq]
    push_cast
    ring⟩

theorem quadraticEmbedding_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (quadraticEmbedding d) := by
  apply Zsqrtd.lift_injective
  intro n h
  have hpos : 0 < (d : ℤ) := by exact_mod_cast hd
  nlinarith [mul_self_nonneg n]

theorem quadraticEmbedding_apply (d : ℕ) (a b : ℤ) :
    quadraticEmbedding d ⟨a,b⟩ =
      (a : ℂ) + (b : ℂ)*((Real.sqrt (d : ℝ) : ℂ)*Complex.I) := by
  rfl

/-- A phase identity in the quadratic order gives the same identity after
substitution of a root of −d modulo a prime power. -/
theorem evaluate_squared_phase {d p N k : ℕ} {r sign : ℤ}
    (a b M : Fin k → ℤ)
    (hroot : (p : ℤ)^N ∣ r^2+d)
    (hphase : (∏ i, (⟨a i,b i⟩ : Zsqrtd (-(d : ℤ))))^2 =
      (sign : Zsqrtd (-(d : ℤ))) * ((∏ i : Fin k, M i : ℤ) : Zsqrtd (-(d : ℤ)))^2) :
    (p : ℤ)^N ∣ (∏ i : Fin k, (a i+r*b i))^2 - sign*(∏ i : Fin k, M i)^2 := by
  have hzero : ((r^2+(d : ℤ) : ℤ) : ZMod (p^N)) = 0 := by
    have hdvd : ((p^N : ℕ) : ℤ) ∣ 0 - (r^2+(d : ℤ)) := by
      simpa only [zero_sub, dvd_neg, Int.natCast_pow] using hroot
    simpa only [Int.cast_zero] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (r^2+(d : ℤ)) 0 (p^N)).2 hdvd
  have hz : (r : ZMod (p^N)) * (r : ZMod (p^N)) = ((-(d : ℤ) : ℤ) : ZMod (p^N)) := by
    push_cast at hzero ⊢
    linear_combination hzero
  let ev : Zsqrtd (-(d : ℤ)) →+* ZMod (p^N) := Zsqrtd.lift ⟨r, hz⟩
  have hev (i : Fin k) : ev ⟨a i,b i⟩ = ((a i+r*b i : ℤ) : ZMod (p^N)) := by
    change (a i : ZMod (p^N)) + (b i : ZMod (p^N))*(r : ZMod (p^N)) = _
    push_cast
    ring
  have hr := congrArg ev hphase
  simp only [map_mul, map_pow, map_prod, map_intCast, hev] at hr
  have hcast : ((sign*(∏ i : Fin k, M i)^2 : ℤ) : ZMod (p^N)) =
      (((∏ i : Fin k, (a i+r*b i))^2 : ℤ) : ZMod (p^N)) := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod] at hr ⊢
    exact hr.symm
  simpa only [Int.natCast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast

/-- In a rational angle block, the squared phase of the normalized
complementary rotations is a sign. -/
theorem squared_phase_of_quadrants {d k : ℕ} (hd : 0 < d)
    (a b M : Fin k → ℤ) (angle : Fin k → ℝ) (quarters : ℤ)
    (hsum : (∑ i, angle i) = (quarters : ℝ)*π/2)
    (hsin : ∀ i, (M i : ℝ)*Real.sin (angle i) = a i)
    (hcos : ∀ i, (M i : ℝ)*Real.cos (angle i) = (b i : ℝ)*Real.sqrt (d : ℝ)) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      (∏ i, (⟨a i,b i⟩ : Zsqrtd (-(d : ℤ))))^2 =
        (sign : Zsqrtd (-(d : ℤ))) * ((∏ i : Fin k, M i : ℤ) : Zsqrtd (-(d : ℤ)))^2 := by
  classical
  let β : Fin k → ℝ := fun i => π/2 - angle i
  have hβ : (∑ i, β i) = ((k : ℝ) - (quarters : ℝ))*π/2 := by
    simp [β, Finset.sum_sub_distrib, hsum, nsmul_eq_mul]
    ring
  have hfactor (i : Fin k) :
      quadraticEmbedding d ⟨a i,b i⟩ = (M i : ℂ)*Complex.exp ((β i : ℂ)*Complex.I) := by
    have hs : ((M i : ℝ) : ℂ) * (Real.sin (angle i) : ℂ) = (a i : ℂ) := by
      exact_mod_cast hsin i
    have hc : ((M i : ℝ) : ℂ) * (Real.cos (angle i) : ℂ) =
        (b i : ℂ)*(Real.sqrt (d : ℝ) : ℂ) := by exact_mod_cast hcos i
    rw [quadraticEmbedding_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [β, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    simp only [Complex.ofReal_intCast] at hs hc
    rw [mul_add, ← mul_assoc (M i : ℂ) (Real.cos (angle i) : ℂ), hs, hc]
    ring
  have hproduct :
      (∏ i, quadraticEmbedding d ⟨a i,b i⟩) =
      ((∏ i : Fin k, M i : ℤ) : ℂ)*Complex.exp (((∑ i, β i : ℝ) : ℂ)*Complex.I) := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Int.cast_prod]
    rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  let m : ℤ := (k : ℤ) - quarters
  let sign : ℤ := if Even m then 1 else -1
  refine ⟨sign, by dsimp [sign]; split <;> simp, ?_⟩
  apply quadraticEmbedding_injective d hd
  simp only [map_mul, map_pow, map_prod, map_intCast, hproduct]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hphase : (2 : ℂ) * (((∑ i, β i : ℝ) : ℂ)*Complex.I) =
      (m : ℂ)*((π : ℂ)*Complex.I) := by
    rw [hβ]
    push_cast [m]
    ring
  norm_num only [Nat.cast_ofNat]
  rw [hphase, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  by_cases hm : Even m <;> simp [sign, hm]

end A398490
