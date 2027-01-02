import Strip

/-!
The plane alone suffices at every finite exponent. The line
classification and the failure at two concern the same operator norms
and the same class of smooth compact inputs.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

variable {g h : ℝ → ℝ} {f : E → ℝ} {p : ℝ} {j m : ℕ}

theorem coord_le (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (z : E) (j : ℕ) :
    |iteratedDeriv j g (X z) * h (Y z)| ≤ D (prod g h) j z := by
  induction j generalizing g with
  | zero =>
    simp [iteratedDeriv_zero,D,norm_iteratedFDeriv_zero,prod,Real.norm_eq_abs]
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact (ih (contDiff_infty_iff_deriv.mp hg).2).trans (bounds hg hh j z).1

theorem Q_pos (hp : 0 < p) (hg : ContDiff ℝ ∞ g) (gs : HasCompactSupport g)
    (gn : g ≠ 0) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (hn : h ≠ 0) (j : ℕ) :
    0 < Q p (prod g h) j := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (nz_iter hg gs gn j)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  change iteratedDeriv j g x ≠ 0 at hx
  change h y ≠ 0 at hy
  have H := (abs_pos.mpr (mul_ne_zero hx hy)).trans_le (coord_le hg hh (xy x y) j)
  refine lt_of_le_of_ne lpNorm_nonneg fun he => H.ne ?_
  unfold Q at he
  rw [eq_comm,lpNorm_eq_zero (mem_any (smooth hg hh) (compact gs hs) _ _)
      (ENNReal.ofReal_pos.mpr hp).ne',
    (cont (smooth hg hh) j).ae_eq_iff_eq volume continuous_zero] at he
  rw [he,Pi.zero_apply]

theorem flat_ne (n : ℕ) : flat n ≠ 0 := by
  intro h
  have he := congrFun h 0
  rw [flat,clip,zero_add,sub_zero,smoothTransition.one_of_one_le le_rfl,
    smoothTransition.one_of_one_le (by linarith [length_nonneg n] : 1 ≤ ExactMidpoint.length n + 1),
    one_mul,one_mul,Pi.zero_apply] at he
  exact one_ne_zero he

/-- Strict violations occur at all orders in the plane if p differs from 2. -/
theorem plane_orders (hp : 1 ≤ p) (hn : p ≠ 2) (hj : 0 < j) (hm : j < m) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧
      Q p f 0 ^ (m-j) * Q p f m ^ j < Q p f j ^ m := by
  obtain ⟨g,hg,gs,gw,hr⟩ := violates hp hj hm hn
  obtain ⟨n,h⟩ := (transport hp hg gs hm (j := j) hr).exists
  have gn : g ≠ 0 := by
    intro he
    have H := (gw 0).2
    subst g
    simp [N,iter_norm] at H
  have hf := smooth hg (flat_smooth n)
  have hs := compact gs (flat_compact n)
  exact ⟨_,hf,hs,(fun k => ⟨mem_any hf hs k p,Q_pos (by linarith) hg gs gn
    (flat_smooth n) (flat_compact n) (flat_ne n) k⟩),h⟩

/-- Failure in one fixed dimension at *all* finite equal exponents. -/
theorem every_p (hp : 1 ≤ p) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧
      Q p f 0 * Q p f 2 < Q p f 1 ^ 2 := by
  by_cases hn : p = 2
  · subst p
    obtain ⟨n,h⟩ := gap_eventually.exists
    have hg := clip_smooth (signal_smooth 0) n
    have hs := clip_compact n (signal 0)
    have h0 := pure_ne n
    have hf := smooth hg hg
    have ht := compact hs hs
    refine ⟨_,hf,ht,fun k => ⟨mem_any hf ht k _,Q_pos (by norm_num) hg hs h0 hg hs h0 k⟩,?_⟩
    simpa only [Q,nrm,bump,wave,ENNReal.ofReal_ofNat] using h
  · simpa only [Nat.reduceSub,pow_one] using plane_orders hp hn (by decide : 0 < 1)
      (by decide : 1 < 2)

/-- The three interpolation points are separated by 1/2, in the coordinates
of the problem in dimension two. The input even works for every anchor. -/
theorem all_coordinates (hp : 1 ≤ p) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧
      ∀ a : ℝ → ℝ, ¬ ∃ (s : Set ℝ) (F : ℝ → ℝ),
        a p ∈ s ∧ a p - 1/2 ∈ s ∧ a p - 2/2 ∈ s ∧
        (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => log (F t)) ∧
        F (a p) = Q p f 0 ∧ F (a p - 1/2) = Q p f 1 ∧ F (a p - 2/2) = Q p f 2 := by
  obtain ⟨f,hf,hs,hw,h⟩ := every_p hp
  refine ⟨f,hf,hs,hw,?_⟩
  rintro a ⟨s,F,ha,_,hb,_,hc,hx,hy,hz⟩
  have hc' := hc.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hc'
  rw [show (1:ℝ)/2*a p + 1/2*(a p-2/2) = a p-1/2 by ring,hx,hy,hz] at hc'
  have hl := Real.log_lt_log (mul_pos (hw 0).2 (hw 2).2) h
  rw [Real.log_mul (hw 0).2.ne' (hw 2).2.ne',Real.log_pow,Nat.cast_ofNat] at hl
  linarith only [hc',hl]

end Plane
