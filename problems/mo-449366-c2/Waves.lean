import Orders

/-!
One smooth compactly supported input violates every intermediate
order at once, for any finite test set of exponents on the same side
of two. The sign of the third harmonic is prescribed.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace ExactMidpoint
variable {p a t : ℝ} {j m : ℕ}

theorem negative_variation (hp : 1 ≤ p) (ha : (p-2)*a < 0) : variation p * a < 0 := by
  have h : (p+2)*variation p = p*(p-2)*coeff p 0 := by_parts hp
  have hz : (p+2)*(variation p*a) = p * coeff p 0 * ((p-2)*a) := by
    linear_combination a * h
  apply neg_of_mul_neg_right _ (by linarith : 0 ≤ p+2)
  rw [hz]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (coeff_pos hp)) ha

/-- A definite sign for all sufficiently small positive steps. -/
theorem directional (hp : 1 ≤ p) (ha : (p-2)*a < 0) (hj : 0 < j) (hm : j < m) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), defect p j m (weight m * a * s) < 0 := by
  have h := defect_deriv hp hj hm
  let c := weight m * a
  have d : HasDerivAt (defect p j m) (gap j m * variation p * coeff p 0 ^ (m-1))
      (c*0) := by rwa [mul_zero]
  have e := d.comp (0:ℝ) ((hasDerivAt_id' 0).const_mul c)
  have he : gap j m * variation p * coeff p 0 ^ (m-1) * (c*1) < 0 := by
    have hg := signed_gap hj hm
    have hv := negative_variation hp ha
    have hz := pow_pos (coeff_pos hp) (m-1)
    have H := mul_neg_of_pos_of_neg (mul_pos hg hz) hv
    unfold c
    linarith only [H]
  have hlt := e.tendsto_slope_zero_right.eventually (gt_mem_nhds he)
  filter_upwards [hlt,self_mem_nhdsWithin] with s h1 hs
  change 0 < s at hs
  simp only [Function.comp_apply,smul_eq_mul,zero_add,mul_zero,defect_zero hm,sub_zero] at h1
  exact neg_of_mul_neg_right h1 (inv_nonneg.mpr hs.le)

def wave (t : ℝ) (n : ℕ) := clip n (signal t)

/-- The cutoff error is absorbed once sufficiently many periods are used. -/
theorem transfer (hp : 0 < p) (hm : j < m) (h : defect p j m t < 0) :
    ∀ᶠ n in atTop, N p (wave t n) 0 ^ (m-j) * N p (wave t n) m ^ j <
      N p (wave t n) j ^ m := by
  have hl := limit hp (signal_smooth t) (signal_periodic t)
  have h0 := hl 0
  have h1 := hl j
  have h2 := hl m
  simp only [iteratedDeriv_zero] at h0
  rw [signal_moment] at h1 h2
  have e := ((h0.pow (m-j)).mul (h2.pow j)).eventually_lt (h1.pow m) (sub_neg.mp h)
  filter_upwards [e,eventually_gt_atTop 0] with n hn hpos
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel hm.le] at hn
  apply lt_of_not_ge
  intro hi
  exact hn.not_ge (div_le_div_of_nonneg_right
    ((norm_order hp j m (clip_smooth (signal_smooth t) n)).mp hi) (by positivity))

def Reverse (p : ℝ) (j m : ℕ) (f : ℝ → ℝ) : Prop :=
  N p f 0 ^ (m-j) * N p f m ^ j < N p f j ^ m

theorem all_orders (P : Finset ℝ) (m : ℕ) (ha : ∀ p ∈ P, 1 ≤ p ∧ (p-2)*a < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ p ∈ P, ∀ j ∈ Finset.Ioo 0 m,
      Reverse p j m (wave (weight m * a * s) n) := by
  have H : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ P, ∀ j ∈ Finset.Ioo 0 m,
      defect p j m (weight m * a * s) < 0 := by
    apply P.eventually_all.mpr
    intro p hp
    apply (Finset.Ioo 0 m).eventually_all.mpr
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hj
    exact directional (ha p hp).1 (ha p hp).2 hl hu
  filter_upwards [H] with s hs
  apply P.eventually_all.mpr
  intro p hp
  apply (Finset.Ioo 0 m).eventually_all.mpr
  intro j hj
  exact transfer (lt_of_lt_of_le zero_lt_one (ha p hp).1) (Finset.mem_Ioo.mp hj).2 (hs p hp j hj)

/-- A single nonzero smooth test works for *every* exponent listed and
every interior order. No lower bound on the separation from 2 is needed. -/
theorem one_input (P : Finset ℝ) (m : ℕ) (ha : ∀ p ∈ P, 1 ≤ p ∧ (p-2)*a < 0) :
    ∃ (s : ℝ) (n : ℕ) (f : ℝ → ℝ), 0 < s ∧ f = wave (weight m * a * s) n ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f ≠ 0 ∧
      ∀ p ∈ P, (∀ k, MemLp (OMA.S_mo_449366_c2.D f k) (ENNReal.ofReal p) volume ∧
        0 < N p f k) ∧ ∀ j, 0 < j → j < m → Reverse p j m f := by
  have hn : ∀ᶠ s in 𝓝[>] (0:ℝ), -1 < weight m * a * s := by
    have h : Tendsto (fun s : ℝ => weight m * a * s) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero,id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
          (tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ)))).const_mul (weight m * a)
    exact h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨s,hs,hb,hs'⟩ := ((all_orders P m ha).and (hn.and self_mem_nhdsWithin)).exists
  obtain ⟨n,hg⟩ := hs.exists
  let t := weight m * a * s
  have ho : wave t n ≠ 0 := by
    intro he
    have hz := congrFun he 0
    rw [wave,clip,zero_add,sub_zero,smoothTransition.one_of_one_le le_rfl,
      smoothTransition.one_of_one_le (by linarith [length_nonneg n] : 1 ≤ length n + 1),
      one_mul,one_mul,signal_eq, mul_zero,cos_zero,mul_one,Pi.zero_apply] at hz
    change -1 < t at hb
    linarith only [hb,hz]
  have hc := clip_smooth (signal_smooth t) n
  have hk := clip_compact n (signal t)
  exact ⟨s,n,wave t n,hs',rfl,hc,hk,ho,fun p hp =>
    ⟨fun k => ⟨norm_mem hc hk k p, nz_N (lt_of_lt_of_le zero_lt_one (ha p hp).1) hc hk ho k⟩,
      fun j hj hm => hg p hp j (Finset.mem_Ioo.mpr ⟨hj,hm⟩)⟩⟩

end ExactMidpoint
