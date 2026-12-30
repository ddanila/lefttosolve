import Mathlib

/-!
Comparison with Section 1 of Samuel Korsky, *An Upper Bound for the Pyjama
Problem*, Hexagon 2612.01649v1. The covering result is an explicit hypothesis.
This file verifies the passage from its distance, angles and size estimate to
the exterior statement of Green 41. It does not import an open conjecture.
-/

namespace PyjamaComparison

open Complex Set Pointwise Filter

-- The definitions here are the ones in Green41 and the R2 reduction.
def pyjamaSet (ε : ℝ) : Set ℂ :=
  { z | ∃ k : ℤ, |z.re - (k : ℝ)| ≤ ε }

def H2 : Prop :=
  ∃ C : ℝ, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
    ∃ B : Finset ℝ, (B.card : ℝ) ≤ ε ^ (-C) ∧
      {z : ℂ | ε⁻¹ < ‖z‖} ⊆ ⋃ θ ∈ B, exp (θ * I) • pyjamaSet ε

/-- Theorem 1.1 unpacked as a finite family of unit complex numbers.
Removing repeated rotations never increases the count. -/
def fullCover : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioo 0 η, ∃ U : Finset ℂ,
    (U.card : ℝ) ≤ ε⁻¹ * (Real.log ε⁻¹) ^ c ∧
    ∀ z : ℂ, ∃ u ∈ U, ‖u‖ = 1 ∧
      Metric.infDist (u * z).re (range (Int.cast : ℤ → ℝ)) ≤ ε

/-- A nearest integer attains the distance even at a tie. -/
theorem nearest (x : ℝ) :
    Metric.infDist x (range (Int.cast : ℤ → ℝ)) = |x - (round x : ℝ)| := by
  apply le_antisymm
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem (mem_range_self (round x))
  · refine (Metric.le_infDist (range_nonempty _)).mpr ?_
    rintro y ⟨k, rfl⟩
    rw [Real.dist_eq]
    exact round_le x k

theorem rotation {ε : ℝ} {u z : ℂ} (hu : ‖u‖ = 1)
    (hhit : Metric.infDist (u * z).re (range (Int.cast : ℤ → ℝ)) ≤ ε) :
    z ∈ exp (↑(-u.arg) * I) • pyjamaSet ε := by
  have he := norm_mul_exp_arg_mul_I u
  rw [hu, ofReal_one, one_mul] at he
  rw [nearest] at hhit
  refine mem_smul_set.mpr ⟨u * z, ⟨round (u * z).re, hhit⟩, ?_⟩
  rw [smul_eq_mul, ofReal_neg, neg_mul, exp_neg, he, inv_mul_cancel_left₀]
  exact norm_ne_zero_iff.mp (by simp [hu])

/-- The fixed logarithmic loss fits into one extra inverse power. -/
theorem size (c : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ ε : ℝ, 0 < ε → ε ≤ T⁻¹ →
    ε⁻¹ * (Real.log ε⁻¹) ^ c ≤ ε ^ (-(2 : ℝ)) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 by norm_num)).bound one_pos)
  refine ⟨max A 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro ε hε hT
  have hx : max A 1 ≤ ε⁻¹ :=
    (le_inv_comm₀ (lt_of_lt_of_le one_pos (le_max_right _ _)) hε).2 hT
  have h := hA ε⁻¹ ((le_max_left _ _).trans hx)
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at h
  rw [Real.rpow_neg hε.le, Real.rpow_two, ← inv_pow, pow_two]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (inv_nonneg.mpr hε.le)

/-- The angular family covers the entire plane with exponent two. -/
theorem plane (h : fullCover) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
      ∃ B : Finset ℝ, (B.card : ℝ) ≤ ε ^ (-(2 : ℝ)) ∧
        ∀ z : ℂ, z ∈ ⋃ θ ∈ B, exp (θ * I) • pyjamaSet ε := by
  classical
  obtain ⟨c, _, η, hη, hU⟩ := h
  obtain ⟨T, hT, hs⟩ := size c
  refine ⟨min (η / 2) T⁻¹, by positivity, ?_⟩
  rintro ε ⟨hε, he⟩
  have hη' : ε < η := lt_of_le_of_lt (he.trans (min_le_left _ _)) (half_lt_self hη)
  obtain ⟨U, hcard, hhit⟩ := hU ε ⟨hε, hη'⟩
  let f : ℂ → ℝ := fun u => -u.arg
  refine ⟨U.image f, ?_, ?_⟩
  · have hb : ((U.image f).card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_image_le
    exact hb.trans (hcard.trans (hs ε hε (he.trans (min_le_right _ _))))
  · intro z
    obtain ⟨u, hu, hunit, hh⟩ := hhit z
    exact mem_iUnion.mpr ⟨f u, mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem f hu, rotation hunit hh⟩⟩

theorem exterior (h : fullCover) : H2 := by
  obtain ⟨ε₀, h₀, hB⟩ := plane h
  refine ⟨2, ε₀, h₀, ?_⟩
  intro ε hε
  obtain ⟨B, hc, hcov⟩ := hB ε hε
  exact ⟨B, hc, fun z _ => hcov z⟩

end PyjamaComparison

#print axioms PyjamaComparison.nearest
#print axioms PyjamaComparison.rotation
#print axioms PyjamaComparison.size
#print axioms PyjamaComparison.plane
#print axioms PyjamaComparison.exterior
