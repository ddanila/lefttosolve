import OMAStatements.S_oeis_a398490

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

/-- A chord-length certificate is valid for minor arcs, and a major arc
has half-angle at least 3/2 radians. -/
theorem half_angle_lower {s angle : ℝ} (hpos : 0 < angle)
    (hs : Real.sin angle = s) :
    (if angle ≤ π / 2 then s else 3 / 2) ≤ angle := by
  split
  · rw [← hs]
    exact Real.sin_le hpos.le
  · linarith [Real.pi_gt_three]

/-- Summing a score cancels its ideal-exponent contributions. -/
theorem bound_from_scores {k : ℕ} (charge lower angle : Fin k → ℝ)
    (weight minimum target : ℝ) (hweight : 0 ≤ weight) (hminimum : 0 < minimum)
    (hbalanced : ∑ i, charge i = 0) (htotal : ∑ i, angle i ≤ π)
    (hlower : ∀ i, lower i ≤ angle i)
    (hscores : ∀ i, minimum ≤ charge i + weight * lower i)
    (hcertificate : (22 / 7 : ℝ) * weight < target * minimum) :
    (k : ℝ) < target := by
  have hstep (i : Fin k) : minimum ≤ charge i + weight * angle i :=
    (hscores i).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlower i) hweight) _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hbalanced, zero_add] at hsum
  have hpi : π ≤ (22 / 7 : ℝ) := by linarith [Real.pi_lt_d20]
  apply (lt_of_mul_lt_mul_right ?_ hminimum.le)
  calc
    (k : ℝ) * minimum ≤ weight * ∑ i, angle i := hsum
    _ ≤ weight * (22 / 7 : ℝ) := mul_le_mul_of_nonneg_left (htotal.trans hpi) hweight
    _ < target * minimum := by simpa [mul_comm weight] using hcertificate

/-- Extract the half-angle parametrization of a polygon from the merged statement. -/
theorem half_angles_of_inscribable {r k : ℕ} (h : Inscribable r k) :
    ∃ (side : Fin k → ℕ) (angle : Fin k → ℝ),
      (∀ i, 0 < side i ∧ side i ≤ 2 * r) ∧
      (∀ i, 0 < angle i) ∧ (∑ i, angle i) = π ∧
      ∀ i, (side i : ℝ) = 2 * r * Real.sin (angle i) := by
  obtain ⟨_, side, central, hside, hcentral, hsum, hchord⟩ := h
  refine ⟨side, fun i => central i / 2, ?_, fun i => div_pos (hcentral i) (by norm_num), ?_, hchord⟩
  · intro i
    refine ⟨hside i, ?_⟩
    have hu : (side i : ℝ) ≤ 2 * (r : ℝ) := by
      rw [hchord i]
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (central i / 2))
        (show 0 ≤ 2 * (r : ℝ) by positivity)
    exact_mod_cast hu
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum]
    ring

/-- The squarefree part of a nonzero natural number exists by removing square divisors. -/
theorem exists_squarefree_factor (n : ℕ) (hn : n ≠ 0) :
    ∃ d b : ℕ, Squarefree d ∧ n = d * b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, by simp⟩
    · have hbad : ∃ p : ℕ, ∃ _ : p.Prime, p * p ∣ n := by
        simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] using hsf
      obtain ⟨p, hp, m, hm⟩ := hbad
      have hm0 : m ≠ 0 := by
        intro he
        apply hn
        simp [hm, he]
      have hlt : m < n := by
        rw [hm]
        have hp' := hp.two_le
        calc
          m = 1 * m := by simp
          _ < (p * p) * m := Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hm0)
      obtain ⟨d, b, hd, hb⟩ := ih m hlt hm0
      exact ⟨d, p * b, hd, by rw [hm, hb]; ring⟩

/-- A nondiameter integer chord determines a positive squarefree class. -/
theorem squarefree_chord {r side : ℕ} {angle : ℝ} (hsmall : side < 2 * r)
    (hs : (side : ℝ) = 2 * r * Real.sin angle) :
    ∃ d b : ℕ, Squarefree d ∧ 0 < b ∧
      side^2 + d * b^2 = (2 * r)^2 ∧
      (2 * (r : ℝ) * Real.cos angle)^2 = (d : ℝ) * (b : ℝ)^2 := by
  have hlt : side^2 < (2 * r)^2 := by gcongr
  obtain ⟨d, b, hd, hdb⟩ :=
    exists_squarefree_factor ((2 * r)^2 - side^2) (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))
  have he : side^2 + d * b^2 = (2 * r)^2 := by omega
  refine ⟨d, b, hd, ?_, he, ?_⟩
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hdb
    omega
  · have her : (side : ℝ)^2 + (d : ℝ) * (b : ℝ)^2 = (2 * (r : ℝ))^2 := by
      exact_mod_cast he
    have htrig := congrArg (fun x : ℝ => (2 * (r : ℝ))^2 * x)
      (Real.sin_sq_add_cos_sq angle)
    rw [hs] at her
    nlinarith

/-- Divide the chord equation by the common square of the coordinates. -/
theorem primitive_chord_data {x y d r : ℕ} (hx : 0 < x)
    (h : x^2 + d * y^2 = r^2) :
    ∃ g a b M : ℕ, 0 < g ∧ a.Coprime b ∧ M ∣ r ∧
      x = g * a ∧ y = g * b ∧ r = g * M ∧ a^2 + d * b^2 = M^2 := by
  let g := x.gcd y
  let a := x / g
  let b := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have ha : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hb : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have he : g^2 * (a^2 + d * b^2) = r^2 := by
    calc
      _ = (g * a)^2 + d * (g * b)^2 := by ring
      _ = r^2 := by rw [ha, hb, h]
  have hdiv : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).1
    ⟨a^2 + d * b^2, he.symm⟩
  let M := r / g
  have hM : g * M = r := Nat.mul_div_cancel' hdiv
  refine ⟨g, a, b, M, hg, Nat.coprime_div_gcd_div_gcd hg, ⟨g, ?_⟩,
    ha.symm, hb.symm, hM.symm, ?_⟩
  · rw [Nat.mul_comm]
    exact hM.symm
  · apply Nat.mul_left_cancel (pow_pos hg 2)
    rw [he, ← hM, mul_pow]

/-- The integer inequalities used by the field tables imply the real
per-chord bounds. Only the cancellation of the signed charges is external. -/
theorem bound_from_integer_scores {k : ℕ} (a M : Fin k → ℕ) (angle : Fin k → ℝ)
    (charge : Fin k → ℤ) (weight floor : ℤ) (target : ℕ)
    (hw₀ : 0 ≤ weight) (hfloor : 0 < floor)
    (hcertificate : (22 / 7 : ℝ) * (weight : ℝ) < (target : ℝ) * (floor : ℝ))
    (hM : ∀ i, 0 < M i) (hangle : ∀ i, 0 < angle i) (hsum : ∑ i, angle i ≤ π)
    (hsin : ∀ i, Real.sin (angle i) = (a i : ℝ) / (M i : ℝ))
    (hbalance : ∑ i, (if angle i ≤ π / 2 then charge i else -charge i) = 0)
    (hminor : ∀ i, floor * (M i : ℤ) ≤ charge i * (M i : ℤ) + weight * (a i : ℤ))
    (hmajor : ∀ i, 2 * floor ≤ -2 * charge i + 3 * weight) :
    k < target := by
  classical
  let oriented : Fin k → ℝ := fun i =>
    ((if angle i ≤ π / 2 then charge i else -charge i : ℤ) : ℝ)
  let lower : Fin k → ℝ := fun i => if angle i ≤ π / 2 then (a i : ℝ) / (M i : ℝ) else 3/2
  have hw : 0 ≤ (weight : ℝ) := by exact_mod_cast hw₀
  have hfloor' : 0 < (floor : ℝ) := by exact_mod_cast hfloor
  have hbal : ∑ i, oriented i = 0 := by
    unfold oriented
    exact_mod_cast hbalance
  have hlow (i : Fin k) : lower i ≤ angle i := half_angle_lower (hangle i) (hsin i)
  have hscore (i : Fin k) : (floor : ℝ) ≤ oriented i + (weight : ℝ) * lower i := by
    by_cases hi : angle i ≤ π / 2
    · simp only [oriented, lower, hi, ↓reduceIte]
      have h : (floor : ℝ) * (M i : ℝ) ≤ (charge i : ℝ) * (M i : ℝ) + (weight : ℝ) * (a i : ℝ) := by
        exact_mod_cast hminor i
      calc
        (floor : ℝ) ≤ ((charge i : ℝ) * (M i : ℝ) + (weight : ℝ)*(a i : ℝ)) / (M i : ℝ) :=
          (le_div_iff₀ (by exact_mod_cast hM i)).mpr h
        _ = _ := by
          have hm : (M i : ℝ) ≠ 0 := by exact_mod_cast (hM i).ne'
          field_simp [hm]
    · simp only [oriented, lower, hi, ↓reduceIte, Int.cast_neg]
      have h : 2 * (floor : ℝ) ≤ -2 * (charge i : ℝ) + 3 * (weight : ℝ) := by
        exact_mod_cast hmajor i
      linarith
  have hr := bound_from_scores oriented lower angle (weight : ℝ) (floor : ℝ) (target : ℝ) hw
    hfloor' hbal hsum hlow hscore hcertificate
  exact_mod_cast hr

end A398490
