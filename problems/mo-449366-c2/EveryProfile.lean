import AllOrders
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2


/-!
Consequences in the problem's interpolation coordinates. The anchor may
be prescribed even after choosing the counterexample. No regularity of
the anchor function is needed.
-/

variable {m j : ℕ} {p : ℝ}

/-- The logarithmic chord inequality in coordinates shifted by half the order. -/
theorem inevitable (u : ℕ → ℝ) (hu : ∀ k, 0 < u k)
    (hj : 0 < j) (hm : j < m) (v : ℝ) {s : Set ℝ} {F : ℝ → ℝ}
    (hv : v ∈ s) (hw : v - (m:ℝ)/2 ∈ s)
    (hc : ConvexOn ℝ s (fun t => log (F t)))
    (hx : F v = u 0) (hy : F (v - (j:ℝ)/2) = u j)
    (hz : F (v - (m:ℝ)/2) = u m) :
    u j ^ m ≤ u 0 ^ (m-j) * u m ^ j := by
  have hp : (0:ℝ) < m := by exact_mod_cast hj.trans hm
  have ht : (j:ℝ) < m := by exact_mod_cast hm
  have hc' := hc.2 hv hw
    (div_nonneg (sub_nonneg.mpr ht.le) hp.le)
    (div_nonneg (Nat.cast_nonneg j) hp.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at hc'
  rw [show ((m:ℝ)-j)/m*v + (j:ℝ)/m*(v-m/2) = v-j/2 by field_simp; ring,
    hx,hy,hz] at hc'
  by_contra! h
  have hl := Real.log_lt_log (mul_pos (pow_pos (hu 0) _) (pow_pos (hu m) _)) h
  rw [Real.log_mul (pow_pos (hu 0) _).ne' (pow_pos (hu m) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hm.le] at hl
  field_simp at hc'
  linarith only [hc',hl]

/-- At every finite exponent and any fixed highest order, one function
rules out the proposed positive log-convex interpolation at every
intermediate integer order, including for the anchor p ↦ 1/p. -/
theorem every_profile (hp : 1 ≤ p) (hm : 1 < m) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ k, MemLp (D f k) (ENNReal.ofReal p) volume ∧ 0 < Q p f k) ∧
      ∀ a : ℝ → ℝ, ∀ j : ℕ, 0 < j → j < m →
        ¬ ∃ (s : Set ℝ) (F : ℝ → ℝ), a p ∈ s ∧ a p - (j:ℝ)/2 ∈ s ∧
          a p - (m:ℝ)/2 ∈ s ∧ (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => log (F t)) ∧
          F (a p) = Q p f 0 ∧ F (a p - (j:ℝ)/2) = Q p f j ∧
          F (a p - (m:ℝ)/2) = Q p f m := by
  obtain ⟨f,hf,hs,hw,h⟩ := every_chord hp hm
  refine ⟨f,hf,hs,hw,?_⟩
  rintro a j hj hjm ⟨s,F,ha,_,hb,_,hc,hx,hy,hz⟩
  exact (h j hj hjm).not_ge (inevitable (Q p f) (fun k => (hw k).2)
    hj hjm (a p) ha hb hc hx hy hz)

end Tilt
