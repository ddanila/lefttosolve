import CertifiedField
import PhaseTorsion

namespace A398490

open scoped Real

noncomputable def chordRadical (d : ℕ) : ℂ := (Real.sqrt (d : ℝ) : ℂ) * Complex.I

theorem chordRadical_sq (d : ℕ) : chordRadical d ^ 2 = -(d : ℂ) := by
  have hs : ((Real.sqrt (d : ℝ) : ℂ)^2) = d := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  rw [chordRadical, mul_pow, hs, Complex.I_sq, mul_neg_one]

/-- The two orientations of a doubled chord angle have the same rational
part and opposite radical coefficients. -/
theorem chord_phase_pair {a b d M : ℕ} {θ : ℝ}
    (hM : 0 < M) (hθ : 0 ≤ θ) (hπ : θ ≤ π)
    (hnorm : a^2 + d * b^2 = M^2) (hsin : Real.sin θ = (a : ℝ) / (M : ℝ)) :
    ∃ x y : ℚ,
      Complex.exp (2 * (θ : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (θ : ℂ) * Complex.I)) = (x : ℂ) - (y : ℂ) * chordRadical d := by
  let c : ℚ := if θ ≤ π / 2 then b else -(b : ℚ)
  let x : ℚ := 1 - 2 * ((a : ℚ) / M)^2
  let y : ℚ := 2 * ((a : ℚ) / M) * (c / M)
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc : Real.cos θ = ((c : ℝ) / M) * Real.sqrt (d : ℝ) := by
    have h := primitive_chord_cos hM hθ hπ hnorm hsin
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hm).2
    rw [mul_comm (Real.cos θ), h]
    by_cases ht : θ ≤ π / 2 <;> simp [c, ht]
  have hre : Real.cos (2 * θ) = (x : ℝ) := by
    rw [Real.cos_two_mul_eq_one_sub, hsin]
    push_cast [x]
    rfl
  have him : Real.sin (2 * θ) = (y : ℝ) * Real.sqrt (d : ℝ) := by
    rw [Real.sin_two_mul, hsin, hc]
    push_cast [y]
    ring
  have hpos :
      Complex.exp ((↑(2 * θ) : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hre, him, chordRadical]
    push_cast
    ring
  have hneg :
      Complex.exp ((↑(-(2 * θ)) : ℂ) * Complex.I) = (x : ℂ) - (y : ℂ) * chordRadical d := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      hre, him, chordRadical]
    push_cast
    ring
  exact ⟨x, y, by simpa using hpos, by simpa only [Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, neg_mul] using hneg⟩

/-- Rational quadratic coordinates are preserved when the chord phases of
one squarefree class are multiplied. -/
theorem block_phase_pair {ι : Type*} (d : ℕ) (s : Finset ι) (θ : ι → ℝ)
    (chord : ∀ i ∈ s, ∃ x y : ℚ,
      Complex.exp (2 * (θ i : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (θ i : ℂ) * Complex.I)) = (x : ℂ) - (y : ℂ) * chordRadical d) :
    ∃ x y : ℚ,
      Complex.exp (2 * (↑(∑ i ∈ s, θ i) : ℂ) * Complex.I) =
        (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (↑(∑ i ∈ s, θ i) : ℂ) * Complex.I)) =
        (x : ℂ) - (y : ℂ) * chordRadical d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, b, ha, hb⟩ := chord i (Finset.mem_insert_self _ _)
    obtain ⟨x, y, hx, hy⟩ := ih (fun j hj => chord j (Finset.mem_insert_of_mem hj))
    refine ⟨a*x - (d : ℚ)*b*y, a*y + b*x, ?_, ?_⟩
    · rw [Finset.sum_insert hi, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, ha, hx]
      push_cast
      linear_combination b.cast * y.cast * chordRadical_sq d
    · rw [Finset.sum_insert hi, Complex.ofReal_add, mul_add, add_mul, neg_add, Complex.exp_add, hb, hy]
      push_cast
      linear_combination b.cast * y.cast * chordRadical_sq d

end A398490
