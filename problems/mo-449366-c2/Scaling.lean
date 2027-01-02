import Gap
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Use reciprocal coordinates for the scaling parameter and use the proposed
coordinates separately to test logarithmic convexity.
-/

variable {m j : ℕ} {u v w L R q p r : ℝ} {f : E → ℝ}

def Fits (f : E → ℝ) (j m : ℕ) (q p r : ℝ) (a : ℝ → ℝ) : Prop :=
  ∃ (s : Set ℝ) (F : ℝ → ℝ), a q ∈ s ∧ a p - (j:ℝ)/2 ∈ s ∧ a r - (m:ℝ)/2 ∈ s ∧
    (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => log (F t)) ∧
    F (a q) = Q q f 0 ∧ F (a p - (j:ℝ)/2) = Q p f j ∧ F (a r - (m:ℝ)/2) = Q r f m

theorem reject (a : ℝ → ℝ)
    (h : Gap f j m q p r (left j (a q - a p)) (right j m (a p - a r))) :
    ¬ Fits f j m q p r a := by
  let L := left j (a q - a p)
  let R := right j m (a p - a r)
  obtain ⟨hl,hr,_,_,_,he⟩ := h
  have hd : 0 < L + R := add_pos hl hr
  rintro ⟨s,F,ha,_,hb,_,hc,hx,hy,hz⟩
  have hb' := hc.2 ha hb (div_nonneg hr.le hd.le : 0 ≤ R/(L+R))
    (div_nonneg hl.le hd.le : 0 ≤ L/(L+R)) (by rw [← add_div,add_comm R,div_self hd.ne'])
  simp only [smul_eq_mul] at hb'
  have hu : R/(L+R)*a q + L/(L+R)*(a r - (m:ℝ)/2) = a p - (j:ℝ)/2 := by
    field_simp
    unfold L R left right
    ring
  rw [hu,hx,hy,hz,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at hb'
  exact he.not_ge (by simpa only [mul_comm _ (L+R)] using (le_div_iff₀ hd).mp hb')

def Scaling (j m : ℕ) (q p r θ : ℝ) : Prop :=
  (j:ℝ)/m < θ ∧ θ < 1 ∧
    1/p - (j:ℝ)/2 = (1-θ)*(1/q) + θ*(1/r - (m:ℝ)/2)

def Strong (f : E → ℝ) (j m : ℕ) (q p r : ℝ) : Prop :=
  MemLp (D f 0) (ENNReal.ofReal q) volume ∧ MemLp (D f j) (ENNReal.ofReal p) volume ∧
    MemLp (D f m) (ENNReal.ofReal r) volume ∧
    0 < Q q f 0 ∧ 0 < Q p f j ∧ 0 < Q r f m ∧
    (∃ θ, Scaling j m q p r θ ∧ Q q f 0 ^ (1-θ) * Q r f m ^ θ < Q p f j)

theorem weighted (h : Gap f j m q p r L R) :
    Q q f 0 ^ (1-L/(L+R)) * Q r f m ^ (L/(L+R)) < Q p f j := by
  obtain ⟨hl,hr,ha,hb,hc,he⟩ := h
  have hd := add_pos hl hr
  have ha' := Real.rpow_pos_of_pos ha (1-L/(L+R))
  have hc' := Real.rpow_pos_of_pos hc (L/(L+R))
  rw [← Real.log_lt_log_iff (mul_pos ha' hc') hb,Real.log_mul ha'.ne' hc'.ne',
    Real.log_rpow ha,Real.log_rpow hc,show 1-L/(L+R) = R/(L+R) by field_simp; ring,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div, div_lt_iff₀ hd]
  rw [mul_comm (log _)]
  exact he

theorem strict_scale (hj : 0 < j) (hm : j < m)
    (hq : 0 < q) (hr : 0 < r) (hqp : q < p) (hrp : r < p)
    (hl : L = left j (1/q-1/p)) (hu : R = right j m (1/p-1/r))
    (hL : 0 < L) (hR : 0 < R) : Scaling j m q p r (L/(L+R)) := by
  have hd := add_pos hL hR
  have hm' : (j:ℝ) < m := by exact_mod_cast hm
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hl' : (j:ℝ)/2 < L := by
    rw [hl,left]
    linarith only [one_div_lt_one_div_of_lt hq hqp]
  have hr' : R < ((m:ℝ)-j)/2 := by
    rw [hu,right]
    linarith only [one_div_lt_one_div_of_lt hr hrp]
  refine ⟨(div_lt_div_iff₀ (hj'.trans hm') hd).mpr ?_, (div_lt_one hd).mpr (by linarith), ?_⟩
  · linarith only [mul_lt_mul_of_pos_left hl' (sub_pos.mpr hm'),
      mul_lt_mul_of_pos_left hr' hj']
  · have H : 1 - L/(L+R) = R/(L+R) := by field_simp; ring
    rw [H,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd.ne']
    rw [hl,hu,left,right]
    ring

theorem mixed (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hj : 0 < j) (hm : j < m) (hq : 0 < q) (hr : 0 < r) (hqp : q < p) (hrp : r < p)
    (h : Gap f j m q p r (left j (1/q - 1/p)) (right j m (1/p - 1/r))) :
    Strong f j m q p r := by
  have hh := strict_scale hj hm hq hr hqp hrp rfl rfl h.1 h.2.1
  exact ⟨mem_any hf hs 0 q,mem_any hf hs j p,mem_any hf hs m r,
    h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,_,hh,weighted h⟩

end Mixed
