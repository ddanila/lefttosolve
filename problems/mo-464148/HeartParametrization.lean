import Mathlib

namespace MO464148

def discriminant (s : ℝ) : ℝ := 4 + s ^ 2 - 4 * s ^ 3

theorem exists_radius_sq : ∃ R ∈ Set.Ioo (1 : ℝ) 2, discriminant R = 0 := by
  have hc : Continuous discriminant := by unfold discriminant; fun_prop
  have h := intermediate_value_Icc' (a := (1 : ℝ)) (b := 2) (by norm_num)
    hc.continuousOn
  have hzero : (0 : ℝ) ∈ Set.Icc (discriminant 2) (discriminant 1) := by
    norm_num [discriminant]
  obtain ⟨R, hR, h0⟩ := h hzero
  refine ⟨R, ⟨lt_of_le_of_ne hR.1 ?_, lt_of_le_of_ne hR.2 ?_⟩, h0⟩
  · intro he
    rw [← he] at h0
    norm_num [discriminant] at h0
  · intro he
    rw [he] at h0
    norm_num [discriminant] at h0

def radicand (R s : ℝ) : ℝ := 4 * s ^ 2 + (4 * R - 1) * s + 4 * R ^ 2 - R

theorem discriminant_factor {R : ℝ} (hR : discriminant R = 0) (s : ℝ) :
    discriminant s = (R - s) * radicand R s := by
  unfold discriminant radicand at *
  linear_combination hR

theorem radicand_pos {R s : ℝ} (hR : 1 < R) (hs : 0 ≤ s) :
    0 < radicand R s := by
  unfold radicand
  have h := mul_nonneg (show 0 ≤ 4 * R - 1 by linarith) hs
  have h' := mul_pos (show 0 < R by linarith) (show 0 < 4 * R - 1 by linarith)
  nlinarith [sq_nonneg s]

noncomputable def horizontal (R t : ℝ) : ℝ := Real.sqrt R * Real.sin t

noncomputable def ordinate (R t : ℝ) : ℝ :=
  let u := horizontal R t
  (u ^ 2 + Real.sqrt R * Real.cos t * Real.sqrt (radicand R (u ^ 2))) / 2

theorem ordinate_quadratic {R : ℝ} (hR : 1 < R) (hD : discriminant R = 0) (t : ℝ) :
    ordinate R t ^ 2 - horizontal R t ^ 2 * ordinate R t + horizontal R t ^ 6 - 1 = 0 := by
  let u := horizontal R t
  let q := radicand R (u ^ 2)
  let d := Real.sqrt R * Real.cos t * Real.sqrt q
  have hs : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt (by linarith)
  have hq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (radicand_pos hR (sq_nonneg u)).le
  have hc : (Real.sqrt R * Real.cos t) ^ 2 = R - u ^ 2 := by
    rw [mul_pow, hs]
    change R * Real.cos t ^ 2 = R - (Real.sqrt R * Real.sin t) ^ 2
    rw [mul_pow, hs]
    nlinarith [congrArg (fun z : ℝ => R * z) (Real.sin_sq_add_cos_sq t)]
  have hd : d ^ 2 = discriminant (u ^ 2) := by
    change (Real.sqrt R * Real.cos t * Real.sqrt q) ^ 2 = _
    rw [mul_pow, hc, hq, discriminant_factor hD]
  change ((u ^ 2 + d) / 2) ^ 2 - u ^ 2 * ((u ^ 2 + d) / 2) + u ^ 6 - 1 = 0
  unfold discriminant at hd
  linear_combination hd / 4

theorem parametrized_heart {R : ℝ} (hR : 1 < R) (hD : discriminant R = 0) (t : ℝ) :
    ((horizontal R t ^ 3) ^ 2 + ordinate R t ^ 2 - 1) ^ 3 =
      (horizontal R t ^ 3) ^ 2 * ordinate R t ^ 3 := by
  let u := horizontal R t
  let y := ordinate R t
  have hq := ordinate_quadratic hR hD t
  have h : (u ^ 3) ^ 2 + y ^ 2 - 1 = u ^ 2 * y := by
    change y ^ 2 - u ^ 2 * y + u ^ 6 - 1 = 0 at hq
    linear_combination hq
  change ((u ^ 3) ^ 2 + y ^ 2 - 1) ^ 3 = (u ^ 3) ^ 2 * y ^ 3
  rw [h]
  ring

private theorem exists_cube (x : ℝ) : ∃ u : ℝ, u ^ 3 = x := by
  let b := |x| + 1
  have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg x]
  have hc : Continuous (fun t : ℝ => t ^ 3) := by fun_prop
  have h := intermediate_value_Icc (a := -b) (b := b) (by linarith) hc.continuousOn
  have hpow : b ≤ b ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b ^ 2 - 1 by nlinarith)]
  obtain ⟨u, _, hu⟩ := h (show x ∈ Set.Icc ((-b)^3) (b^3) by
    constructor
    · have h' := neg_abs_le x
      dsimp [b] at hpow
      dsimp [b]
      nlinarith
    · have h' := le_abs_self x
      dsimp [b] at hpow
      linarith)
  exact ⟨u, hu⟩

private theorem circle_angle {R a b : ℝ} (hR : 0 < R) (h : a^2 + b^2 = R) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      Real.sqrt R * Real.cos t = a ∧ Real.sqrt R * Real.sin t = b := by
  let r := Real.sqrt R
  let z : ℂ := ⟨a/r, b/r⟩
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hrsq : r^2 = R := Real.sq_sqrt hR.le
  have hf : Complex.normSq z = 1 := by
    change (a/r)*(a/r) + (b/r)*(b/r) = 1
    field_simp
    nlinarith
  have hz : ‖z‖ = 1 := by
    have hh := Complex.normSq_eq_norm_sq z
    rw [hf] at hh
    nlinarith [norm_nonneg z]
  have hne : z ≠ 0 := fun hzero => by simp [hzero] at hz
  refine ⟨z.arg, abs_le.mp (Complex.abs_arg_le_pi z), ?_, ?_⟩
  · rw [Complex.cos_arg hne, hz, div_one]
    change r * (a / r) = a
    field_simp
  · rw [Complex.sin_arg, hz, div_one]
    change r * (b / r) = b
    field_simp

theorem heart_covered {R x y : ℝ} (hR : 1 < R) (hD : discriminant R = 0)
    (hxy : (x^2 + y^2 - 1)^3 = x^2 * y^3) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi,
      horizontal R t ^ 3 = x ∧ ordinate R t = y := by
  obtain ⟨u, hu⟩ := exists_cube x
  have hcube : (x^2 + y^2 - 1)^3 = (u^2 * y)^3 := by
    rw [hxy, ← hu]
    ring
  have he := (show Function.Injective (fun a : ℝ => a^3) from
    Odd.pow_injective (by decide : Odd (3 : ℕ))) hcube
  rw [← hu] at he
  let q := radicand R (u^2)
  have hq : 0 < q := radicand_pos hR (sq_nonneg u)
  have hs : (Real.sqrt q)^2 = q := Real.sq_sqrt hq.le
  have hsne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  let a := (2*y-u^2) / Real.sqrt q
  have hsq : (2*y-u^2)^2 = discriminant (u^2) := by
    unfold discriminant
    linear_combination 4 * he
  have hcircle : a^2 + u^2 = R := by
    change ((2*y-u^2) / Real.sqrt q)^2 + u^2 = R
    rw [div_pow, hs, hsq, discriminant_factor hD]
    change (R-u^2)*q / q + u^2 = R
    rw [mul_div_cancel_right₀ _ hq.ne']
    ring
  obtain ⟨t, ht, hc, hsin⟩ := circle_angle (by linarith : 0 < R) hcircle
  have hh : horizontal R t = u := hsin
  refine ⟨t, ht, by rw [hh, hu], ?_⟩
  unfold ordinate
  rw [hh, hc]
  change (u^2 + ((2*y-u^2) / Real.sqrt q) * Real.sqrt q) / 2 = y
  rw [div_mul_cancel₀ _ hsne]
  ring

open scoped ContDiff in
theorem contDiff_heart {R : ℝ} (hR : 1 < R) :
    ContDiff ℝ ∞ (fun t => (horizontal R t ^ 3, ordinate R t)) := by
  have hh : ContDiff ℝ ∞ (horizontal R) := by
    unfold horizontal
    fun_prop
  have hq : ContDiff ℝ ∞ (fun t => radicand R (horizontal R t ^ 2)) := by
    unfold radicand
    fun_prop
  have hs : ContDiff ℝ ∞ (fun t => Real.sqrt (radicand R (horizontal R t ^ 2))) :=
    hq.sqrt (fun t => (radicand_pos hR (sq_nonneg (horizontal R t))).ne')
  have hc : ContDiff ℝ ∞ (fun t => Real.sqrt R * Real.cos t) := by fun_prop
  have ho : ContDiff ℝ ∞ (ordinate R) := ((hh.pow 2).add (hc.mul hs)).div_const 2
  exact (hh.pow 3).prodMk ho

end MO464148
