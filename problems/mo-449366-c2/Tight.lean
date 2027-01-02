import Envelope
import Waves

/-!
The constant one is sharp at p = 2 but no nonzero compact input
attains it. The cutoffs of a single cosine are an extremizing sequence.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint
variable {j m : ℕ} {f : ℝ → ℝ} {p : ℝ}

/-- The harmonic oscillator has no compactly supported nontrivial solution.
Its mechanical energy would be constant and would vanish off the support. -/
theorem residual_ne (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : f ≠ 0) {t : ℝ} (ht : 0 < t) :
    (fun x => t * f x + deriv (deriv f) x) ≠ 0 := by
  intro he
  let G (x : ℝ) := t * (f x)^2 + (deriv f x)^2
  obtain ⟨hd,hg⟩ := contDiff_infty_iff_deriv.mp hf
  have hk := (contDiff_infty_iff_deriv.mp hg).1
  have H (x : ℝ) : HasDerivAt G 0 x := by
    have e : t*f x + deriv (deriv f) x = 0 := congrFun he x
    have h := (((hd x).hasDerivAt.pow 2).const_mul t).add ((hk x).hasDerivAt.pow 2)
    convert h using 1 <;> try rfl
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linear_combination -2 * deriv f x * e
  have hc := is_const_of_deriv_eq_zero (fun x => (H x).differentiableAt) (fun x => (H x).deriv)
  have hcpt : IsCompact (tsupport f) := hs
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hcpt.ne_univ
  have h0 : G y = 0 := by
    have h1 : y ∉ tsupport (deriv f) := fun h => hy (tsupport_deriv_subset h)
    simp [G,image_eq_zero_of_notMem_tsupport hy,image_eq_zero_of_notMem_tsupport h1]
  apply hn
  funext x
  change f x = 0
  by_contra hx
  have hh : 0 < G x := add_pos_of_pos_of_nonneg (mul_pos ht (sq_pos_of_ne_zero hx)) (sq_nonneg _)
  exact hh.ne ((hc x y).trans h0).symm

theorem strict_two (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hn : f ≠ 0) :
    energy 2 (deriv f) ^ 2 < energy 2 f * energy 2 (deriv (deriv f)) := by
  have h0 : 0 < energy 2 f := by simpa using nz_energy (by norm_num : (0:ℝ) < 2) hf hs hn 0
  have h1 : 0 < energy 2 (deriv f) := by
    simpa using nz_energy (by norm_num : (0:ℝ) < 2) hf hs hn 1
  let t := energy 2 (deriv f) / energy 2 f
  have ht := div_pos h1 h0
  have hk := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2
  have hc : ContDiff ℝ ∞ (fun x => t * f x + deriv (deriv f) x) :=
    (contDiff_const.mul hf).add hk
  have h := nz_energy (by norm_num : (0:ℝ) < 2) hc
    ((show HasCompactSupport (fun x => t * f x) from hs.mul_left).add hs.deriv.deriv) (residual_ne hf hs hn ht) 0
  rw [iteratedDeriv_zero,square_residual hf hs] at h
  unfold t at h
  field_simp at h
  linarith

theorem strict_chord (u : ℕ → ℝ) (hu : ∀ i, 2 * u (i+1) ≤ u i + u (i+2))
    (h0 : 2 * u 1 < u 0 + u 2) (hj : 0 < j) (hm : j < m) :
    (m:ℝ)*u j < ((m-j:ℕ):ℝ)*u 0 + j*u m := by
  let v (k : ℕ) := if k = 0 then 2*u 1-u 2 else u k
  have hv : ∀ i, 2 * v (i+1) ≤ v i + v (i+2) := by
    rintro (_|i)
    · simp [v]
    · simpa only [v, Nat.succ_ne_zero, ↓reduceIte] using hu (i+1)
  have h := chord v hv hm.le
  simp only [v,hj.ne',(hj.trans hm).ne',if_false,if_true] at h
  exact h.trans_lt (add_lt_add_left
    (mul_lt_mul_of_pos_left (by linarith only [h0] : 2*u 1-u 2 < u 0)
      (by exact_mod_cast Nat.sub_pos_of_lt hm : 0 < ((m-j:ℕ):ℝ))) _)

/-- Strictness at every interior order, in the statement's norms. -/
theorem strict_orders (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : f ≠ 0) (hj : 0 < j) (hm : j < m) :
    N 2 f j ^ m < N 2 f 0 ^ (m-j) * N 2 f m ^ j := by
  have he (k : ℕ) := nz_N (by norm_num : (0:ℝ) < 2) hf hs hn k
  have hz (k : ℕ) : energy 2 (iteratedDeriv k f) = N 2 f k ^ 2 := by
    rw [← norm_power (by norm_num) hf,Real.rpow_two]
  have h (k : ℕ) : 2*log (N 2 f (k+1)) < log (N 2 f k) + log (N 2 f (k+2)) := by
    have H := strict_two (smooth_iter hf k) (compact_iter hs k) (nz_iter hf hs hn k)
    rw [← iteratedDeriv_succ,← iteratedDeriv_succ,hz,hz,hz] at H
    have t := Real.log_lt_log (pow_pos (pow_pos (he _) _) _) H
    rw [Real.log_mul (pow_pos (he _) _).ne' (pow_pos (he _) _).ne'] at t
    simp only [log_pow, Nat.cast_ofNat] at t
    linarith only [t]
  rw [← log_lt_log_iff (pow_pos (he _) _) (mul_pos (pow_pos (he _) _) (pow_pos (he _) _)),
    log_pow,log_mul (pow_pos (he _) _).ne' (pow_pos (he _) _).ne',log_pow,log_pow]
  exact strict_chord (fun k => log (N 2 f k)) (fun k => (h k).le) (h 0) hj hm

def ratio (p : ℝ) (j m : ℕ) (f : ℝ → ℝ) :=
  N p f j ^ m / (N p f 0 ^ (m-j) * N p f m ^ j)

theorem pure_ne (n : ℕ) : wave 0 n ≠ 0 := by
  intro h
  have H := congrFun h 0
  rw [wave,clip,zero_add,sub_zero,smoothTransition.one_of_one_le le_rfl,
    smoothTransition.one_of_one_le (by linarith [length_nonneg n] : 1 ≤ length n + 1),
    one_mul,one_mul,signal_eq, mul_zero,cos_zero,zero_mul,add_zero,Pi.zero_apply] at H
  exact one_ne_zero H

theorem pure_limit (hp : 1 ≤ p) (j : ℕ) :
    Tendsto (fun n : ℕ => N p (wave 0 n) j / (n:ℝ)^(1/p)) atTop (𝓝 (coeff p 0 ^ (1/p))) := by
  have h0 : 0 < p := by linarith
  have h := limit h0 (signal_smooth 0) (signal_periodic 0) j
  rw [signal_moment, mul_zero] at h
  apply (h.rpow_const (p := 1/p) (Or.inl (coeff_pos hp).ne')).congr
  intro n
  have hf := clip_smooth (signal_smooth 0) n
  rw [Real.div_rpow (energy_nonneg _ _) (by positivity),← norm_power h0 hf,
    ← Real.rpow_mul (by exact lpNorm_nonneg),mul_one_div_cancel h0.ne',Real.rpow_one]
  rfl

/-- Cutoffs of the *unperturbed* cosine approach ratio one at every p. -/
theorem ratio_limit (hp : 1 ≤ p) (hm : j < m) :
    Tendsto (fun n : ℕ => ratio p j m (wave 0 n)) atTop (𝓝 1) := by
  have hc := Real.rpow_pos_of_pos (coeff_pos hp) (1/p)
  have h := ((pure_limit hp j).pow m).div
    (((pure_limit hp 0).pow (m-j)).mul ((pure_limit hp m).pow j))
    (mul_pos (pow_pos hc _) (pow_pos hc _)).ne'
  rw [← pow_add,Nat.sub_add_cancel hm.le,div_self (pow_pos hc _).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [ratio,div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hm.le]
  exact div_div_div_cancel_right₀ (by positivity) _ _

theorem sharp_two (hj : 0 < j) (hm : j < m) :
    IsLUB {r : ℝ | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f ≠ 0 ∧
      r = ratio 2 j m f} 1 := by
  constructor
  · rintro _ ⟨f,hf,hs,hn,rfl⟩
    have he (k : ℕ) := nz_N (by norm_num : (0:ℝ) < 2) hf hs hn k
    exact ((div_lt_one (mul_pos (pow_pos (he _) _) (pow_pos (he _) _))).mpr
      (strict_orders hf hs hn hj hm)).le
  · intro r hr
    apply le_of_tendsto (ratio_limit (by norm_num : (1:ℝ) ≤ 2) hm)
    exact Eventually.of_forall fun n => hr ⟨_,clip_smooth (signal_smooth 0) n,
      clip_compact n _, pure_ne n, rfl⟩

end ExactMidpoint
