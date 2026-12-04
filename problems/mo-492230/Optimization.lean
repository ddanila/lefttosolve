import OMAStatements.S_mo_492230
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MO492230

open OMA.S_mo_492230 Finset
open scoped NNReal

private theorem score_upper {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ : Fin n → ℝ) : score w φ θ ≤ ∑ e, w e := by
  unfold score
  exact sum_le_sum fun e _ => mul_le_of_le_one_right (hw e) (Real.cos_le_one _)

private theorem score_set_bdd {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    BddAbove {v | ∃ θ : Fin n → ℝ, inBox θ ∧ score w φ θ = v} :=
  ⟨∑ e, w e, fun _ ⟨θ, _, hv⟩ => hv ▸ score_upper w φ hw θ⟩

private theorem score_set_nonempty {n : ℕ} (w φ : Edge n → ℝ) :
    {v | ∃ θ : Fin n → ℝ, inBox θ ∧ score w φ θ = v}.Nonempty :=
  ⟨_, fun _ => 0, fun _ => ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩

private theorem score_le_best {n : ℕ} (w φ : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (θ : Fin n → ℝ) (hθ : inBox θ) : score w φ θ ≤ best w φ :=
  le_csSup (score_set_bdd w φ hw) ⟨θ, hθ, rfl⟩

private theorem abs_score_gram_sub_le {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z y : Edge n → ℂ) (θ : Fin n → ℝ) :
    |score w (fun e => (z e).arg) θ - score w (fun e => (y e).arg) θ| ≤
      ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖ := by
  unfold score
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw e)]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  simpa only [sub_eq_add_neg, add_assoc] using
    abs_cos_arg_add_sub_le (z e) (y e) (-θ e.val.1 + θ e.val.2)

/-- Passing from pointwise scores to the optimum preserves the phase bound. -/
theorem abs_best_gram_sub_le {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (z y : Edge n → ℂ) :
    |best w (fun e => (z e).arg) - best w (fun e => (y e).arg)| ≤
      ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖ := by
  let φ : Edge n → ℝ := fun e => (z e).arg
  let ψ : Edge n → ℝ := fun e => (y e).arg
  let d := ∑ e, w e * ‖unitPhase (z e) - unitPhase (y e)‖
  change |best w φ - best w ψ| ≤ d
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_score_gram_sub_le w hw z y θ))).trans
      (add_le_add_right (score_le_best w ψ hw θ hθ) d)
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w ψ)
    rintro _ ⟨θ, hθ, rfl⟩
    have h := (neg_le_abs _).trans (abs_score_gram_sub_le w hw z y θ)
    change -(score w φ θ - score w ψ θ) ≤ d at h
    linarith only [h, score_le_best w φ hw θ hθ]

private theorem meshAngle_mem_box {K : ℕ} (hK : 0 < K) (j : Fin (K+1)) :
    meshAngle K j ∈ Set.Icc (-Real.pi) Real.pi := by
  have hp := Real.pi_pos
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  constructor
  · unfold meshAngle
    have := div_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi)
      (Nat.cast_nonneg j.val)) hk.le
    linarith
  · unfold meshAngle
    have h := (div_le_iff₀ hk).mpr (mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ 2 * Real.pi))
    linarith

private theorem round_meshAngle {K : ℕ} (hK : 0 < K) (x : ℝ)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ j : Fin (K+1), |x - meshAngle K j| ≤ Real.pi / K := by
  let t : ℝ := (x + Real.pi) * K / (2 * Real.pi)
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : 0 < 2 * Real.pi := by positivity
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hx.1]) hk.le) hp.le
  have ht1 : t ≤ K := (div_le_iff₀ hp).mpr (by
    convert mul_le_mul_of_nonneg_right (show x + Real.pi ≤ 2 * Real.pi by linarith [hx.2])
      hk.le using 1; ring)
  have hr0 : 0 ≤ round t := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  have hr1 : round t ≤ K := by
    have hr := round_le_add_half t
    have hlt : ((round t : ℤ) : ℝ) < ((K : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
  let j : Fin (K+1) :=
    ⟨(round t).toNat, Nat.lt_succ_of_le (by exact_mod_cast (Int.toNat_le.mpr hr1))⟩
  have hj : (j.val : ℝ) = round t := by
    exact_mod_cast Int.toNat_of_nonneg hr0
  refine ⟨j, ?_⟩
  have hi : x - meshAngle K j = (2 * Real.pi / K) * (t - round t) := by
    generalize round t = r at hj ⊢
    unfold meshAngle t
    rw [hj]
    field_simp; ring
  rw [hi, abs_mul, abs_of_nonneg (div_nonneg hp.le hk.le)]
  calc
    _ ≤ (2 * Real.pi / K) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (abs_sub_round t) (div_nonneg hp.le hk.le)
    _ = _ := by ring

/-- The box optimum exceeds the uniform-grid optimum by at most
the phase rounding allowance times the total weight. -/
theorem best_sub_meshBest_le {n K : ℕ} (hK : 0 < K) (w φ : Edge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    0 ≤ best w φ - meshBest K w φ ∧
      best w φ - meshBest K w φ ≤ (∑ e, w e) * (2 * Real.pi / K) := by
  constructor
  · apply sub_nonneg.mpr
    unfold meshBest
    apply Finset.sup'_le
    intro g _
    exact score_le_best w φ hw _ (fun i => meshAngle_mem_box hK (g i))
  · apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w φ)
    rintro _ ⟨θ, hθ, rfl⟩
    choose g hg using fun i => round_meshAngle hK (θ i) (hθ i)
    have hm : score w φ (fun i => meshAngle K (g i)) ≤ meshBest K w φ :=
      Finset.le_sup' (fun g : Fin n → Fin (K+1) => score w φ (fun i => meshAngle K (g i)))
        (Finset.mem_univ g)
    have hh := abs_score_sub_le (fun e : Edge n => e.val.1) (fun e : Edge n => e.val.2)
      w φ hw θ (fun i => meshAngle K (g i)) (Real.pi / K) hg
    change |score w φ θ - score w φ (fun i => meshAngle K (g i))| ≤ _ at hh
    rw [← mul_div_assoc] at hh
    linarith only [hm, (le_abs_self _).trans hh]

/-- Deterministic bound combining Gram perturbations and the angular grid. -/
theorem abs_best_sub_meshBest_le {n K : ℕ} (hK : 0 < K) (w : Edge n → ℝ)
    (hw : ∀ e, 0 ≤ w e) (z y : Edge n → ℂ) (hz : ∀ e, z e ≠ 0) :
    |best w (fun e => (z e).arg) - meshBest K w (fun e => (y e).arg)| ≤
      (∑ e, w e * (2 * ‖z e - y e‖ / ‖z e‖)) +
        (∑ e, w e) * (2 * Real.pi / K) := by
  let a := best w (fun e => (z e).arg)
  let b := best w (fun e => (y e).arg)
  let c := meshBest K w (fun e => (y e).arg)
  change |a - c| ≤ _
  obtain ⟨hb0, hb⟩ := best_sub_meshBest_le hK w (fun e => (y e).arg) hw
  change 0 ≤ b - c at hb0
  change b - c ≤ _ at hb
  calc
    |a - c| = |(a - b) + (b - c)| := by congr 1; ring
    _ ≤ |a - b| + |b - c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hb0]
      refine add_le_add ((abs_best_gram_sub_le w hw z y).trans ?_) hb
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
      apply (le_div_iff₀ (norm_pos_iff.mpr (hz e))).mpr
      rw [mul_comm]
      exact norm_mul_phase_error_le _ _

/-- If each row changes by at most δ and the rows have norms bounded by one,
each Gram entry changes by at most twice δ. -/
theorem norm_gram_sub_le {J : Type*} [Fintype J] (x y x' y' : EuclideanSpace ℂ J)
    (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (δ : ℝ)
    (hxx' : ‖x - x'‖ ≤ δ) (hyy' : ‖y - y'‖ ≤ δ) :
    ‖inner ℂ y x - inner ℂ y' x'‖ ≤ 2 * δ := by
  have he : inner ℂ y x - inner ℂ y' x' =
      inner ℂ (y - y') x + inner ℂ y' (x - x') := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℂ (y - y') x‖ + ‖inner ℂ y' (x - x')‖ := norm_add_le _ _
    _ ≤ ‖y - y'‖ * ‖x‖ + ‖y'‖ * ‖x - x'‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ 2 * δ := by
      rw [two_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hyy')
        ((mul_le_of_le_one_left (norm_nonneg _) hy').trans hxx')

theorem continuous_best {n : ℕ} (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Continuous (best w) := by
  let W : ℝ≥0 := ⟨∑ e, w e, sum_nonneg fun e _ => hw e⟩
  apply (LipschitzWith.of_dist_le_mul (K := W) (f := best w) ?_).continuous
  intro φ ψ
  rw [Real.dist_eq]
  have hscore (a b : Edge n → ℝ) (θ : Fin n → ℝ) :
      score w a θ - score w b θ ≤ (W : ℝ) * ‖a - b‖ := by
    unfold score
    rw [← sum_sub_distrib, show (W : ℝ) = ∑ e, w e from rfl, sum_mul]
    apply sum_le_sum
    intro e _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw e)
    refine (le_abs_self _).trans ((Real.abs_cos_sub_cos_le _ _).trans ?_)
    have he : a e - θ e.val.1 + θ e.val.2 - (b e - θ e.val.1 + θ e.val.2)
        = (a - b) e := by change _ = a e - b e; ring
    rw [he, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (a - b) e
  have hbest (a b : Edge n → ℝ) :
      best w a - best w b ≤ (W : ℝ) * ‖a - b‖ := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (score_set_nonempty w a)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (sub_le_iff_le_add.mp (hscore a b θ)).trans
      (add_le_add_right (score_le_best w b hw θ hθ) _)
  rw [abs_sub_le_iff]
  exact ⟨by simpa only [dist_eq_norm] using hbest φ ψ,
    by simpa only [dist_eq_norm, norm_sub_rev] using hbest ψ φ⟩

end MO492230
