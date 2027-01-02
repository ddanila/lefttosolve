import Passage
import Threshold

/-!
For finite equal exponents p ≥ 1 and ordinary derivatives of orders
0,1,2 on the real line the midpoint bound with constant one holds for
all smooth compactly supported functions if and only if p = 2.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint
open OMA.S_mo_449366_c2

variable {p : ℝ} {f : ℝ → ℝ}

theorem energy_nonneg (p : ℝ) (g : ℝ → ℝ) : 0 ≤ energy p g :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem square_integral (g : ℝ → ℝ) : energy 2 g = ∫ x, g x * g x := by
  simp only [energy,Real.rpow_two,sq_abs]
  simp only [sq]

/-- Integration by parts with no boundary terms. -/
theorem square_residual (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (t : ℝ) :
    energy 2 (fun x => t * f x + deriv (deriv f) x) =
    t^2 * energy 2 f - 2*t * energy 2 (deriv f) + energy 2 (deriv (deriv f)) := by
  let g := deriv f
  let k := deriv g
  have hc : Continuous f := hf.continuous
  obtain ⟨h0,h1⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨hd,h2⟩ := contDiff_infty_iff_deriv.mp h1
  have hg : Continuous g := h1.continuous
  have hk : Continuous k := h2.continuous
  have isg : HasCompactSupport g := hs.deriv
  have isk : HasCompactSupport k := isg.deriv
  have ia : Integrable (f * f) := (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  have ib : Integrable (g * g) := (hg.mul hg).integrable_of_hasCompactSupport isg.mul_right
  have ic : Integrable (k * k) := (hk.mul hk).integrable_of_hasCompactSupport isk.mul_right
  have id' : Integrable (f * k) := (hc.mul hk).integrable_of_hasCompactSupport hs.mul_right
  have ie : Integrable (f * g) := (hc.mul hg).integrable_of_hasCompactSupport hs.mul_right
  have he : (∫ x, f x * k x) = -energy 2 g := by
    rw [square_integral]
    exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (h0 x).hasDerivAt)
      (fun x _ => (hd x).hasDerivAt) id' ib ie
  have H (x : ℝ) : (t * f x + k x) * (t * f x + k x) =
      (t^2 * (f x * f x) + (2*t) * (f x * k x)) + k x * k x := by ring
  have iu : Integrable (fun x => t^2 * (f x * f x)) := ia.const_mul _
  have iv : Integrable (fun x => (2*t) * (f x * k x)) := id'.const_mul _
  have iz : Integrable (fun x => k x * k x) := ic
  have iw : Integrable (fun x => t^2 * (f x * f x) + (2*t) * (f x * k x)) := iu.add iv
  change energy 2 (fun x => t * f x + k x) = _
  rw [square_integral]
  simp only [H]
  rw [integral_add iw iz,integral_add iu iv,integral_const_mul,integral_const_mul,
    he,← square_integral,← square_integral]
  change _ = t^2 * energy 2 f - 2*t * energy 2 g + energy 2 k
  ring

theorem two : OnLine 2 := by
  intro f hf hs
  let g := deriv f
  let k := deriv g
  have bound (t : ℝ) :
      0 ≤ t^2 * energy 2 f - 2*t * energy 2 g + energy 2 k := by
    rw [← square_residual hf hs t]
    exact energy_nonneg _ _
  change energy 2 g ^ 2 ≤ energy 2 f * energy 2 k
  rcases (energy_nonneg 2 f).eq_or_lt with he|he
  · rcases (energy_nonneg 2 g).eq_or_lt with hg'|hg'
    · simp [← he, ← hg']
    have H := bound ((energy 2 k + 1)/energy 2 g)
    rw [← he,mul_zero,mul_assoc,div_mul_cancel₀ _ hg'.ne'] at H
    linarith [energy_nonneg 2 k]
  · have H := bound (energy 2 g / energy 2 f)
    field_simp at H
    linarith

theorem no_one : ¬ OnLine 1 := by
  intro h
  have hi := (SharpL1.iff_bound 1).mp (fun g hg hs => by
    have H := h g hg hs
    simpa only [one_mul,energy,Real.rpow_one,SharpL1.mass] using H)
  norm_num at hi

theorem exponents (hp : 1 ≤ p) : OnLine p ↔ p = 2 := by
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    exact iff_of_false no_one (by norm_num)
  exact ⟨necessary he, fun e => e.symm ▸ two⟩

def N (p : ℝ) (f : ℝ → ℝ) (j : ℕ) := lpNorm (D f j) (ENNReal.ofReal p) volume

theorem norm_power (hp : 0 < p) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    N p f j ^ p = energy p (iteratedDeriv j f) := by
  have he : D f j = fun x => |iteratedDeriv j f x| := by
    funext x
    rw [D,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have hc : Continuous (iteratedDeriv j f) :=
    (contDiff_infty.mp hf j).continuous_iteratedDeriv j le_rfl
  unfold N
  rw [he, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hc.abs.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs,abs_abs]
  exact Real.rpow_inv_rpow (energy_nonneg _ _) hp.ne'

theorem norm_iff (hp : 0 < p) (hf : ContDiff ℝ ∞ f) :
    N p f 1 ^ 2 ≤ N p f 0 * N p f 2 ↔
      energy p (deriv f)^2 ≤ energy p f * energy p (deriv (deriv f)) := by
  have hn (j : ℕ) : 0 ≤ N p f j := lpNorm_nonneg
  rw [← Real.rpow_le_rpow_iff (sq_nonneg _) (mul_nonneg (hn 0) (hn 2)) hp,
    sq, Real.mul_rpow (hn 1) (hn 1), Real.mul_rpow (hn 0) (hn 2),
    norm_power hp hf, norm_power hp hf, norm_power hp hf,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one,iteratedDeriv_zero,sq]

theorem classification (hp : 1 ≤ p) :
    (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      lpNorm (D g 1) (ENNReal.ofReal p) volume ^ 2 ≤
        lpNorm (D g 0) (ENNReal.ofReal p) volume *
        lpNorm (D g 2) (ENNReal.ofReal p) volume) ↔ p = 2 := by
  have h0 : 0 < p := by linarith
  rw [← exponents hp]
  exact ⟨fun h g hg hs => (norm_iff h0 hg).mp (h g hg hs),
    fun h g hg hs => (norm_iff h0 hg).mpr (h g hg hs)⟩

theorem iter_norm (j : ℕ) (g : ℝ → ℝ) : D g j = fun x => |iteratedDeriv j g x| := by
  funext x
  rw [D,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]

theorem norm_cont (hf : ContDiff ℝ ∞ f) (j : ℕ) : Continuous (D f j) := by
  rw [iter_norm]
  exact ((contDiff_infty.mp hf j).continuous_iteratedDeriv j le_rfl).abs

theorem norm_mem (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (j : ℕ) (p : ℝ) :
    MemLp (D f j) (ENNReal.ofReal p) volume := by
  apply (norm_cont hf j).memLp_of_hasCompactSupport
  rw [iter_norm]
  have hi : HasCompactSupport (iteratedDeriv j f) :=
    HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (support_iter _ j))
  exact hi.abs

theorem norm_zero (hp : 0 < p) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (j : ℕ) :
    N p f j = 0 ↔ D f j = 0 := by
  unfold N
  rw [lpNorm_eq_zero (norm_mem hf hs j p) (ENNReal.ofReal_pos.mpr hp).ne',
    (norm_cont hf j).ae_eq_iff_eq volume continuous_zero]

theorem positive_ends (hp : 0 < p) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h1 : 0 < N p f 1) : 0 < N p f 0 ∧ 0 < N p f 2 := by
  have two0 : (0:ℝ) < 2 := by norm_num
  have h12 : N 2 f 1 ≠ 0 := fun h =>
    h1.ne' ((norm_zero hp hf hs 1).mpr ((norm_zero two0 hf hs 1).mp h))
  have hb : N 2 f 1 ^ 2 ≤ N 2 f 0 * N 2 f 2 :=
    (norm_iff two0 hf).mpr (two f hf hs)
  have he := (sq_pos_of_ne_zero h12).trans_le hb
  have hp0 : N 2 f 0 ≠ 0 := left_ne_zero_of_mul he.ne'
  have hp2 : N 2 f 2 ≠ 0 := right_ne_zero_of_mul he.ne'
  exact ⟨lt_of_le_of_ne lpNorm_nonneg fun e =>
    hp0 ((norm_zero two0 hf hs 0).mpr ((norm_zero hp hf hs 0).mp e.symm)),
    lt_of_le_of_ne lpNorm_nonneg fun e =>
    hp2 ((norm_zero two0 hf hs 2).mpr ((norm_zero hp hf hs 2).mp e.symm))⟩

theorem witness (hp : 1 ≤ p) (hne : p ≠ 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ j, MemLp (D f j) (ENNReal.ofReal p) volume) ∧
      0 < N p f 0 ∧ 0 < N p f 1 ∧ 0 < N p f 2 ∧
      N p f 0 * N p f 2 < N p f 1 ^ 2 := by
  have h := mt (classification hp).mp hne
  push Not at h
  obtain ⟨g,hg,hs,hh⟩ := h
  have h1 : 0 < N p g 1 := by
    refine lt_of_le_of_ne lpNorm_nonneg fun he => ?_
    change N p g 0 * N p g 2 < N p g 1 ^ 2 at hh
    rw [← he, zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    exact (mul_nonneg lpNorm_nonneg lpNorm_nonneg).not_gt hh
  obtain ⟨h0,h2⟩ := positive_ends (by linarith : 0 < p) hg hs h1
  exact ⟨g,hg,hs,(fun j => norm_mem hg hs j p),h0,h1,h2,hh⟩

/-- The three interpolation points are equally spaced along the coordinate. -/
def Profile (v x y z : ℝ) : Prop :=
  ∃ (s : Set ℝ) (F : ℝ → ℝ),
    v ∈ s ∧ v-1 ∈ s ∧ v-2 ∈ s ∧
    (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => Real.log (F t)) ∧
    F v = x ∧ F (v-1) = y ∧ F (v-2) = z

theorem affine_max (v b m r : ℝ) :
    ConvexOn ℝ univ
      (fun t => max (b + m * (t - v)) (b + r * (t - v))) := by
  refine ⟨convex_univ, ?_⟩
  intro t _ u _ α β hα hβ he
  simp only [smul_eq_mul]
  have line (d : ℝ) :
      b + d * (α*t + β*u - v) = α * (b + d*(t-v)) + β * (b + d*(u-v)) := by
    linear_combination (d*v-b)*he
  rw [line m,line r]
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ)
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)

theorem profile_iff (v : ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Profile v x y z ↔ y ^ 2 ≤ x * z := by
  rw [← Real.log_le_log_iff (by positivity : 0 < y^2) (mul_pos hx hz),
    Real.log_pow,Real.log_mul hx.ne' hz.ne',Nat.cast_ofNat]
  constructor
  · rintro ⟨s,F,ha,_,hb,_,hc,hx',hy',hz'⟩
    have H := hc.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul] at H
    rw [show (1:ℝ)/2*v + 1/2*(v-2) = v-1 by ring, hx', hy', hz'] at H
    linarith
  · intro h
    let l (t : ℝ) := log y + (log x - log y) * (t - (v-1))
    let r (t : ℝ) := log y + (log y - log z) * (t - (v-1))
    let F (t : ℝ) := Real.exp (max (l t) (r t))
    refine ⟨univ,F,mem_univ _,mem_univ _,mem_univ _,(fun _ _ => exp_pos _),?_,?_,?_,?_⟩
    · simp only [F,log_exp]
      exact affine_max _ _ _ _
    · have h' : max (l v) (r v) = log x := by
        rw [max_eq_left (by unfold l r;linarith)]
        unfold l
        ring
      exact (congrArg Real.exp h').trans (Real.exp_log hx)
    · have h' : max (l (v-1)) (r (v-1)) = log y := by simp [l,r]
      exact (congrArg Real.exp h').trans (Real.exp_log hy)
    · have h' : max (l (v-2)) (r (v-2)) = log z := by
        rw [max_eq_right (by unfold l r;linarith)]
        unfold r
        ring
      exact (congrArg Real.exp h').trans (Real.exp_log hz)

theorem profiles (hp : 1 ≤ p) (a : ℝ → ℝ) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ j, MemLp (D f j) (ENNReal.ofReal p) volume) →
      0 < N p f 0 → 0 < N p f 1 → 0 < N p f 2 →
      Profile (a p) (N p f 0) (N p f 1) (N p f 2)) ↔ p = 2 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hf,hs,hm,h0,h1,h2,hh⟩ := witness hp hn
    exact hh.not_ge ((profile_iff _ h0 h1 h2).mp (h f hf hs hm h0 h1 h2))
  · intro he f hf hs _ h0 h1 h2
    exact (profile_iff _ h0 h1 h2).mpr ((classification hp).mpr he f hf hs)

end ExactMidpoint
