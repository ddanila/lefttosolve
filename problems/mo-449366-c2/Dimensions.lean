import Grid

/-!
For each finite equal exponent the exact profile fails on the line
or the plane. At exponent two the second dimension is necessary
in this construction. Check every nondegeneracy and scaling condition.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2
variable {g : ℝ → ℝ} {f : E → ℝ}

theorem mem (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (k : ℕ) :
    MemLp (D f k) 2 volume :=
  (cont hf k).memLp_of_hasCompactSupport (supp hs k)

theorem pos (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) {k : ℕ} (hn : D f k ≠ 0) :
    0 < nrm f k := by
  refine lt_of_le_of_ne lpNorm_nonneg fun he => hn ?_
  unfold nrm at he
  rw [eq_comm,lpNorm_eq_zero (mem hf hs k) (by norm_num),
    (cont hf k).ae_eq_iff_eq volume continuous_zero] at he
  exact he

theorem ends (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (hn : g ≠ 0) :
    0 < nrm (bump g) 0 ∧ 0 < nrm (bump g) 2 := by
  have hn1 : deriv g ≠ 0 := by simpa using nz_iter hg hs hn 1
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn1
  change g x ≠ 0 at hx
  change deriv g y ≠ 0 at hy
  have ht := smooth hg hg
  have hk := compact hs hs
  constructor
  · apply pos ht hk
    intro he
    have H := congrFun he (xy x x)
    rw [D,norm_iteratedFDeriv_zero,Pi.zero_apply,norm_eq_zero] at H
    exact mul_ne_zero hx hx H
  · apply pos ht hk
    intro he
    have H := congrFun he (xy y y)
    rw [D,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,Pi.zero_apply,
      norm_eq_zero] at H
    have h := hessian hg (xy y y) (xy 1 0) (xy 0 1)
    unfold bump at h
    rw [H] at h
    change (0:ℝ) = (_ * 1 + _ * 0) * 0 + (deriv g y * deriv g y * 1 + _ * 0) * 1 at h
    simp [hy] at h

/-- A two-dimensional strict violation of the midpoint inequality
with all three norms positive. -/
theorem plane_witness :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ j, MemLp (D f j) 2 volume) ∧
      0 < nrm f 0 ∧ 0 < nrm f 1 ∧ 0 < nrm f 2 ∧ nrm f 0 * nrm f 2 < nrm f 1 ^ 2 := by
  obtain ⟨n,h⟩ := gap_eventually.exists
  have hg := clip_smooth (signal_smooth 0) n
  have hs := clip_compact n (signal 0)
  obtain ⟨h0,h2⟩ := ends hg hs (pure_ne n)
  have h1 : 0 < nrm (bump (wave 0 n)) 1 := by
    refine lt_of_le_of_ne lpNorm_nonneg fun he => ?_
    have ht := (mul_pos h0 h2).trans h
    rw [← he] at ht
    simp at ht
  exact ⟨_,smooth hg hg, compact hs hs,mem (smooth hg hg) (compact hs hs),h0,h1,h2,h⟩

theorem dim : Module.finrank ℝ E = 2 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod,Module.finrank_self]

/-- The equal-exponent midpoint subcase with the original dimension scaling. -/
def Mid (p : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (u : V → ℝ),
    let n : ℝ := Module.finrank ℝ V
    let B := fun i => lpNorm (D u i) (ENNReal.ofReal p) μ
    (n = 1 ∨ n = 2) → ContDiff ℝ ∞ u → HasCompactSupport u →
    (∀ i, MemLp (D u i) (ENNReal.ofReal p) μ) → 0 < B 0 → 0 < B 1 → 0 < B 2 →
    ∃ (s : Set ℝ) (F : ℝ → ℝ),
      a p ∈ s ∧ a p - 1/n ∈ s ∧ a p - 2/n ∈ s ∧
      (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => log (F t)) ∧
      F (a p) = B 0 ∧ F (a p - 1/n) = B 1 ∧ F (a p - 2/n) = B 2

theorem profile_plane (a : ℝ → ℝ) : ¬ Mid 2 a := by
  intro he
  obtain ⟨f,hf,hs,hm,h0,h1,h2,h⟩ := plane_witness
  have H := he E volume f
  dsimp only at H
  simp only [dim, Nat.cast_ofNat, ENNReal.ofReal_ofNat] at H
  obtain ⟨s,F,ha,_,hb,_,hc,hx,hy,hz⟩ :=
    H (Or.inr trivial) hf hs hm h0 h1 h2
  have hc' := hc.2 ha hb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hc'
  rw [show (1:ℝ)/2*a 2 + 1/2*(a 2-2/2) = a 2-1/2 by ring,hx,hy,hz] at hc'
  have hl := Real.log_lt_log (mul_pos h0 h2) h
  rw [Real.log_mul h0.ne' h2.ne',Real.log_pow,Nat.cast_ofNat] at hl
  unfold nrm at hl
  linarith only [hc',hl]

theorem no_exponent {p : ℝ} (hp : 1 ≤ p) (a : ℝ → ℝ) : ¬ Mid p a := by
  by_cases hn : p = 2
  · exact hn.symm ▸ profile_plane a
  intro he
  obtain ⟨f,hf,hs,hm,h0,h1,h2,h⟩ := witness hp hn
  have H := he ℝ volume f
  dsimp only at H
  simp only [Module.finrank_self,Nat.cast_one,div_one] at H
  exact h.not_ge ((profile_iff _ h0 h1 h2).mp (H (Or.inl trivial) hf hs hm h0 h1 h2))

theorem restrict {p : ℝ} (hp : 1 ≤ p) {a : ℝ → ℝ} (ha : JensenProfile a) : Mid p a := by
  intro V _ _ _ _ _ μ _ f n B hn hf _ hm h0 h1 h2
  have hn' : 0 < n := by rcases hn with h|h <;> linarith
  have ht : 1/p - 1/n = (1-1/2)*(1/p) + (1/2)*(1/p-2/n) := by ring
  simpa only [Nat.cast_one,Nat.cast_ofNat] using ha V μ f 1 2 p p p (1/2)
    hn' hf (by decide) (by decide) hp hp hp (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_one,Nat.cast_ofNat] using ht) (hm 0) (hm 1) (hm 2) h0 h1 h2

theorem impossible_at_two (a : ℝ → ℝ) : ¬ JensenProfile a :=
  fun h => profile_plane a (restrict (by norm_num) h)

end Plane
