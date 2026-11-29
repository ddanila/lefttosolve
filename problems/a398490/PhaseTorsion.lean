import GaloisPhases
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace A398490

/-- The trace of a phase is its sum with its inverse. A rational trace
remains rational after squaring. -/
private theorem square_trace {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    z^2 + (z^2)⁻¹ = (z + z⁻¹)^2 - 2 := by
  rw [← inv_pow]
  field_simp [hz]
  ring

/-- A phase of two-power order with rational trace has order dividing four. -/
theorem phase_fourth_of_rational_trace {K : Type*} [Field K] [Algebra ℚ K]
    {z : K} {n : ℕ} (hpow : z ^ (2 ^ n : ℕ) = 1)
    (htrace : ∃ q : ℚ, z + z⁻¹ = algebraMap ℚ K q) :
    z^4 = 1 := by
  induction n generalizing z with
  | zero =>
    have hz : z = 1 := by simpa using hpow
    simp [hz]
  | succ n ih =>
    have hz : z ≠ 0 := by
      intro he
      simp [he] at hpow
    obtain ⟨q, hq⟩ := htrace
    have h8 : z^8 = 1 := by
      have h := ih (z := z^2) (by rwa [← pow_mul, Nat.mul_comm 2, ← pow_succ])
        ⟨q^2 - 2, by rw [square_trace z hz, hq, map_sub, map_pow, map_ofNat]⟩
      rwa [← pow_mul] at h
    have h4 : (z^4)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow, show 4 * 2 = 8 by decide, h8]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
    · exact h
    · exfalso
      have hzinv : (z^2)⁻¹ = -z^2 := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, ← pow_add, show 2 + 2 = 4 by decide, h, neg_neg]
      have h' := square_trace z hz
      rw [hzinv, add_neg_cancel, hq, ← map_pow, ← map_ofNat (algebraMap ℚ K), ← map_sub] at h'
      have hq' : q^2 - 2 = 0 := (algebraMap ℚ K).injective (by simpa using h'.symm)
      have hs : IsSquare (2 : ℚ) := ⟨q, by simpa [pow_two] using (sub_eq_zero.mp hq').symm⟩
      exact Nat.prime_two.not_isSquare ((Rat.isSquare_natCast_iff (n := 2)).mp hs)

/-- A non-Gaussian quadratic field cannot supply a phase of order four. -/
theorem phase_square_of_non_gaussian {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {δ z : K} (hδ : δ^2 = -(d : K)) (a b : ℚ)
    (hz : z = algebraMap ℚ K a + algebraMap ℚ K b * δ)
    (hinv : z⁻¹ = algebraMap ℚ K a - algebraMap ℚ K b * δ)
    (hfourth : z^4 = 1) : z^2 = 1 := by
  have hsq : (z^2)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow]; exact hfourth
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hneg : z⁻¹ = -z := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, ← pow_two, h, neg_neg]
    have hzero : algebraMap ℚ K a + algebraMap ℚ K a = 0 := by
      have hsum : z + z⁻¹ = 0 := by rw [hneg, add_neg_cancel]
      rw [hinv, hz] at hsum
      linear_combination hsum
    have ha : a = 0 := by
      have haa : a + a = 0 := (algebraMap ℚ K).injective (by simpa only [map_add, map_zero] using hzero)
      linarith
    rw [ha, map_zero, zero_add] at hz
    have hb : (algebraMap ℚ K (b^2 * (d : ℚ))) = 1 := by
      rw [hz, mul_pow, hδ, mul_neg, neg_eq_iff_eq_neg, ← map_pow] at h
      simpa only [map_mul, map_natCast, neg_neg] using h
    have hb' : b^2 * (d : ℚ) = 1 := (algebraMap ℚ K).injective (by simpa using hb)
    have hb0 : b ≠ 0 := by
      intro he
      simp [he] at hb'
    have hdq : IsSquare (d : ℚ) := ⟨b⁻¹, by
      field_simp
      linear_combination hb'⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hdq
    exact hd1 (by
      have hu : IsUnit m := hd m (by rw [hm])
      simpa [Nat.isUnit_iff.mp hu] using hm)

/-- A fourth power of one for the doubled-angle phase gives a
multiple of π/4 for the original angle. -/
theorem angle_of_phase_fourth (θ : ℝ)
    (h : Complex.exp (2 * (θ : ℂ) * Complex.I)^4 = 1) :
    ∃ m : ℤ, θ = (m : ℝ) * Real.pi / 4 := by
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  norm_num [Complex.mul_I_im, Complex.mul_re] at hi
  refine ⟨m, ?_⟩
  linarith

/-- A square of one for the doubled-angle phase gives a multiple of π/2. -/
theorem angle_of_phase_square (θ : ℝ)
    (h : Complex.exp (2 * (θ : ℂ) * Complex.I)^2 = 1) :
    ∃ m : ℤ, θ = (m : ℝ) * Real.pi / 2 := by
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  norm_num [Complex.mul_I_im, Complex.mul_re] at hi
  exact ⟨m, by linarith⟩

end A398490
