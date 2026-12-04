import Mathlib

namespace MO464148

open Filter
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rayLength (P T : E) (C : ℝ) : ℝ :=
  (C^2 - ‖P‖^2) / (2 * (C - ⟪P,T⟫))

theorem rayLength_den_pos {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    0 < 2 * (C - ⟪P,T⟫) := by
  have h := real_inner_le_norm P T
  rw [hT, mul_one] at h
  linarith

theorem rayLength_pos {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    0 < rayLength P T C := by
  apply div_pos _ (rayLength_den_pos hT hC)
  nlinarith [norm_nonneg P]

theorem rayLength_lt {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    rayLength P T C < C := by
  have hd := rayLength_den_pos hT hC
  have h := real_inner_le_norm P T
  rw [hT, mul_one] at h
  unfold rayLength
  rw [div_lt_iff₀ hd]
  have hC₀ : 0 < C := (norm_nonneg P).trans_lt hC
  nlinarith [sq_pos_of_pos (sub_pos.mpr hC),
    mul_nonneg hC₀.le (sub_nonneg.mpr h)]

theorem reflector_norm {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    ‖P - rayLength P T C • T‖ = C - rayLength P T C := by
  let a := rayLength P T C
  have ha : 0 < a := rayLength_pos hT hC
  have hlt : a < C := rayLength_lt hT hC
  have hden := rayLength_den_pos hT hC
  have heq : a * (2 * (C - ⟪P,T⟫)) = C^2 - ‖P‖^2 := by
    exact div_mul_cancel₀ _ hden.ne'
  change ‖P - a • T‖ = C - a
  apply (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hlt.le)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, hT, mul_one]
  nlinarith only [heq]

theorem reflector_ne_zero {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    P - rayLength P T C • T ≠ 0 := by
  intro h
  have hn := reflector_norm hT hC
  rw [h, norm_zero] at hn
  linarith [rayLength_lt hT hC]

theorem incoming_ne_tangent {P T : E} {C : ℝ} (hT : ‖T‖ = 1) (hC : ‖P‖ < C) :
    ‖P - rayLength P T C • T‖⁻¹ • (P - rayLength P T C • T) ≠ T := by
  let a := rayLength P T C
  let m := P - a • T
  have hn : ‖m‖ = C-a := reflector_norm hT hC
  have hm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr (reflector_ne_zero hT hC)
  intro h
  change ‖m‖⁻¹ • m = T at h
  have h' := congrArg (fun z : E => ‖m‖ • z) h
  rw [smul_smul, mul_inv_cancel₀ hm, one_smul, hn] at h'
  have hp : P = C • T := by
    change P - a • T = (C-a) • T at h'
    rw [sub_smul, sub_left_inj] at h'
    exact h'
  have hCpos : 0 < C := (norm_nonneg P).trans_lt hC
  rw [hp, norm_smul, hT, mul_one, Real.norm_eq_abs,
    abs_of_pos hCpos] at hC
  exact (lt_irrefl _) hC

theorem contDiffOn_rayLength {P T : ℝ → E} {C : ℝ → ℝ} {S : Set ℝ}
    (hP : ContDiffOn ℝ ∞ P S) (hT : ContDiffOn ℝ ∞ T S) (hC : ContDiffOn ℝ ∞ C S)
    (hunit : ∀ t ∈ S, ‖T t‖ = 1) (hlarge : ∀ t ∈ S, ‖P t‖ < C t) :
    ContDiffOn ℝ ∞ (fun t => rayLength (P t) (T t) (C t)) S := by
  unfold rayLength
  have hn : ContDiffOn ℝ ∞ (fun t => ‖P t‖^2) S := hP.norm_sq ℝ
  have hnum : ContDiffOn ℝ ∞ (fun t => C t ^ 2 - ‖P t‖ ^ 2) S := (hC.pow 2).sub hn
  have hden : ContDiffOn ℝ ∞ (fun t => 2 * (C t - ⟪P t,T t⟫)) S :=
    contDiffOn_const.mul (hC.sub (hP.inner ℝ hT))
  exact hnum.div hden (fun t ht => (rayLength_den_pos (hunit t ht) (hlarge t ht)).ne')

theorem unit_tangent_deriv_orthogonal {T : ℝ → E} {t : ℝ} {w : E}
    (hd : HasDerivAt T w t) (hunit : ∀ s, ‖T s‖ = 1) : ⟪T t, w⟫ = 0 := by
  have hn := hd.norm_sq
  have hconst : (fun s => ‖T s‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext s
    simp [hunit]
  rw [hconst] at hn
  have hh := hn.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem optical_derivative {P T : ℝ → E} {a C : ℝ → ℝ} {t speed a' : ℝ} {T' : E}
    (hp : HasDerivAt P (speed • T t) t) (ht : HasDerivAt T T' t)
    (ha : HasDerivAt a a' t) (hc : HasDerivAt C speed t)
    (hunit : ∀ s, ‖T s‖ = 1)
    (hlength : ∀ᶠ s in nhds t, ‖P s - a s • T s‖ = C s - a s)
    (hnorm : ‖P t - a t • T t‖ ≠ 0) :
    let m := P t - a t • T t
    let m' := speed • T t - (a t • T' + a' • T t)
    ⟪m', ‖m‖⁻¹ • m - T t⟫ = 0 := by
  let f := fun s => P s - a s • T s
  let w := speed • T t - (a t • T' + a' • T t)
  have hf : HasDerivAt f w t := hp.sub (ha.smul ht)
  have he : (fun s => (C s - a s) ^ 2) =ᶠ[nhds t] (fun s => ‖f s‖ ^ 2) :=
    hlength.mono (fun _ hs => congrArg (fun r : ℝ => r ^ 2) hs.symm)
  have hsq := hf.norm_sq.congr_of_eventuallyEq he
  have hd := hsq.unique ((hc.sub ha).pow 2)
  have hlength_t : ‖f t‖ = C t - a t := by
    have heq : (fun s => ‖f s‖) =ᶠ[nhds t] (fun s => C s - a s) := hlength
    exact heq.eq_of_nhds
  have hinner : ⟪f t, w⟫ = ‖f t‖ * (speed - a') := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
    change 2 * ⟪f t, w⟫ = 2 * (C t - a t) * (speed - a') at hd
    rw [hlength_t]
    linarith
  have horth := unit_tangent_deriv_orthogonal ht hunit
  have hw : ⟪w, T t⟫ = speed - a' := by
    simp [w, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm (T t) T',
      horth, hunit]
  change ⟪w, ‖f t‖⁻¹ • f t - T t⟫ = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (f t) w, hinner, hw,
    ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul, sub_self]

theorem reflect_eq_tangent [Fact (Module.finrank ℝ E = 2)] {u T w : E}
    (hu : ‖u‖ = 1) (hT : ‖T‖ = 1) (hw : w ≠ 0) (hne : u ≠ T)
    (horth : ⟪w, u - T⟫ = 0) :
    (2 * ⟪u,w⟫ / ‖w‖^2) • w - u = T := by
  have hn : u - T ≠ 0 := sub_ne_zero.mpr hne
  have hsum : ⟪u - T, u + T⟫ = 0 := by
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq, hu, hT, one_pow]
    rw [real_inner_comm T u]
    ring
  have hw' : ⟪u-T,w⟫ = 0 := (real_inner_comm _ _).trans horth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn hw hsum hw')
  have hdot : ⟪T,w⟫ = ⟪u,w⟫ := by
    rw [inner_sub_left] at hw'
    linarith
  have hcoef := congrArg (fun z : E => ⟪z,w⟫) hc
  change ⟪c • w,w⟫ = ⟪u+T,w⟫ at hcoef
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inner_add_left, hdot,
    ← two_mul] at hcoef
  have hc' : 2 * ⟪u,w⟫ / ‖w‖^2 = c :=
    (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))).mpr hcoef.symm
  rw [hc', hc, add_sub_cancel_left]

theorem reflector_singular_iff {u T T' : E} {a s : ℝ}
    (hu : ‖u‖ = 1) (hT : ‖T‖ = 1) (hne : u ≠ T) (ha : a ≠ 0)
    (ht : ⟪T,T'⟫ = 0) (ho : ⟪s • T - a • T', u - T⟫ = 0) :
    s • T - a • T' = 0 ↔ T' = 0 := by
  constructor
  · intro hm
    have hh := congrArg (fun z : E => ⟪z,T'⟫) hm
    simp [inner_sub_left, real_inner_smul_left, ht] at hh
    exact hh.resolve_left ha
  · intro hz
    subst T'
    have hpos : 0 < ‖u-T‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    rw [norm_sub_sq_real, hu, hT] at hpos
    have hneg : ⟪u,T⟫ - 1 ≠ 0 := by
      intro hzero
      nlinarith
    have hs : s * (⟪u,T⟫ - 1) = 0 := by
      rw [mul_sub, mul_one]
      simpa [inner_sub_right, real_inner_smul_left, real_inner_comm u T, hT] using ho
    have hz' : s = 0 := (mul_eq_zero.mp hs).resolve_right hneg
    simp [hz']

end MO464148
