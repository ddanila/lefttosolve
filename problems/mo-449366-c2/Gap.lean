import Varies
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Mixed
open Tilt Plane ExactMidpoint OMA.S_mo_449366_c2

/-!
Convexity violations persist in an open neighborhood of both the
exponents and the proposed horizontal distances. Use the same input
and the same neighborhood at all the intermediate orders.
-/

variable {x : ℝ} {m j : ℕ} {f : E → ℝ}

/-- The order-j log norm must lie strictly above the line with horizontal
distances L and R to its two endpoints. -/
def Gap (f : E → ℝ) (j m : ℕ) (q p r L R : ℝ) : Prop :=
  0 < L ∧ 0 < R ∧ 0 < Q q f 0 ∧ 0 < Q p f j ∧ 0 < Q r f m ∧
  R * log (Q q f 0) + L * log (Q r f m) < (L+R) * log (Q p f j)

def left (j : ℕ) (u : ℝ) := (j:ℝ)/2 + u
def right (j m : ℕ) (v : ℝ) := ((m:ℝ)-j)/2 + v

theorem at_origin (hj : 0 < j) (hm : j < m)
    (hu : ∀ k, 0 < Q x f k)
    (h : Q x f 0 ^ (m-j) * Q x f m ^ j < Q x f j ^ m) :
    Gap f j m x x x (left j 0) (right j m 0) := by
  have hm' : (j:ℝ) < m := by exact_mod_cast hm
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  refine ⟨by unfold left; linarith, by unfold right; linarith,hu 0,hu j,hu m,?_⟩
  have ht := Real.log_lt_log (mul_pos (pow_pos (hu 0) _) (pow_pos (hu m) _)) h
  rw [Real.log_mul (pow_pos (hu 0) _).ne' (pow_pos (hu m) _).ne',
    Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hm.le] at ht
  unfold left right
  linarith only [ht]

abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

theorem near (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hx : 0 < x)
    (h : Gap f j m x x x (left j 0) (right j m 0)) :
    ∀ᶠ z : Params in 𝓝 (x,x,x,0,0),
      Gap f j m z.1 z.2.1 z.2.2.1 (left j z.2.2.2.1) (right j m z.2.2.2.2) := by
  let z₀ : Params := (x,x,x,0,0)
  have hc : ContinuousAt (fun z : Params => z) z₀ := continuousAt_id
  have A : ContinuousAt (fun z : Params => Q z.1 f 0) z₀ :=
    by exact (varies hf hs 0 hx).comp (x := z₀) (f := fun z : Params => z.1) hc.fst
  have B : ContinuousAt (fun z : Params => Q z.2.1 f j) z₀ :=
    by exact (varies hf hs j hx).comp (x := z₀) (f := fun z : Params => z.2.1) hc.snd.fst
  have C : ContinuousAt (fun z : Params => Q z.2.2.1 f m) z₀ :=
    by exact (varies hf hs m hx).comp (x := z₀) (f := fun z : Params => z.2.2.1) hc.snd.snd.fst
  have L : ContinuousAt (fun z : Params => left j z.2.2.2.1) z₀ :=
    continuousAt_const.add hc.snd.snd.snd.fst
  have R : ContinuousAt (fun z : Params => right j m z.2.2.2.2) z₀ :=
    continuousAt_const.add hc.snd.snd.snd.snd
  obtain ⟨hl,hr,ha,hb,hc',hu⟩ := h
  have ee := ((R.mul (A.log ha.ne')).add (L.mul (C.log hc'.ne'))).eventually_lt
    ((L.add R).mul (B.log hb.ne')) hu
  filter_upwards [continuousAt_const.eventually_lt L hl, continuousAt_const.eventually_lt R hr,
    continuousAt_const.eventually_lt A ha, continuousAt_const.eventually_lt B hb,
    continuousAt_const.eventually_lt C hc',ee] with z l r a b c e
  exact ⟨l,r,a,b,c,e⟩

/-- A common radius in the product space for every strict chord. -/
theorem neighborhood (hx : 1 ≤ x) (hm : 1 < m) :
    ∃ (f : E → ℝ) (δ : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < δ ∧
    ∀ (q p r u v : ℝ), |q-x| < δ → |p-x| < δ → |r-x| < δ → |u| < δ → |v| < δ →
    ∀ j, 0 < j → j < m → Gap f j m q p r (left j u) (right j m v) := by
  obtain ⟨f,hf,hs,hw,hh⟩ := every_chord hx hm
  have H : ∀ᶠ z : Params in 𝓝 (x,x,x,0,0), ∀ j ∈ Finset.Ioo 0 m,
      Gap f j m z.1 z.2.1 z.2.2.1 (left j z.2.2.2.1) (right j m z.2.2.2.2) := by
    apply (Finset.Ioo 0 m).eventually_all.mpr
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hj
    exact near hf hs (by linarith : 0 < x) (at_origin h1 h2 (fun k => (hw k).2) (hh j h1 h2))
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨f,δ,hf,hs,hd,?_⟩
  intro q p r u v hq hp hr hu hv j hj hjm
  refine he (y := (q,p,r,u,v)) ?_ j (Finset.mem_Ioo.mpr ⟨hj,hjm⟩)
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
  exact ⟨hq,hp,hr,hu,hv⟩

end Mixed
