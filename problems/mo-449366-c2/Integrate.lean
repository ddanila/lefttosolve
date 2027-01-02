import Margin

/-!
Integrate the separable bound in the plane with its Euclidean volume.
The three derivative norms are literally the D and lpNorm in the problem.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Plane
open ExactMidpoint OMA.S_mo_449366_c2

variable {g h : ℝ → ℝ} {f : E → ℝ}

theorem sq_prod (g h : ℝ → ℝ) :
    (∫ z, (prod g h z)^2) = energy 2 g * energy 2 h := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  have he : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp he, square_integral, square_integral]
  simp only [prod,mul_pow,← sq]
  exact integral_prod_mul (μ := volume) (ν := volume) (fun x => g x^2) (fun y => h y^2)

theorem integrable_sq {u : E → ℝ} (hc : Continuous u) (hs : HasCompactSupport u) :
    Integrable fun z => u z ^ 2 := by
  simp only [sq]
  exact (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right

theorem prod_sq_int (hg : Continuous g) (hs : HasCompactSupport g)
    (hh : Continuous h) (ht : HasCompactSupport h) :
    Integrable fun z => prod g h z ^ 2 :=
  integrable_sq ((hg.comp X.continuous).mul (hh.comp Y.continuous)) (compact hs ht)

theorem margin_cont (hg : ContDiff ℝ ∞ g) : Continuous (margin g) := by
  have hg1 := (contDiff_infty_iff_deriv.mp hg).2
  have hg2 := (contDiff_infty_iff_deriv.mp hg1).2
  exact continuous_const.max ((hg.continuous.abs.min hg2.continuous.abs).sub hg1.continuous.abs)

theorem margin_support (hs : HasCompactSupport g) : HasCompactSupport (margin g) := by
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro x hx
  by_contra hn
  have h := image_eq_zero_of_notMem_tsupport hn
  apply hx
  rw [margin,h,abs_zero,min_eq_left (abs_nonneg _),max_eq_left (by simp)]

theorem cont (hf : ContDiff ℝ ∞ f) (j : ℕ) : Continuous (D f j) :=
  ((contDiff_infty.mp hf j).continuous_iteratedFDeriv (m := j) le_rfl).norm

theorem supp (hs : HasCompactSupport f) (j : ℕ) : HasCompactSupport (D f j) :=
  (hs.iteratedFDeriv (𝕜 := ℝ) j).norm

def nrm (f : E → ℝ) (j : ℕ) := lpNorm (D f j) 2 volume

theorem sq_nrm (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    nrm f j ^ 2 = ∫ z, D f j z ^ 2 := by
  have hc := cont hf j
  have hp : (0:ℝ) < 2 := by norm_num
  rw [nrm,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hc.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← Real.rpow_two]
  exact Real.rpow_inv_rpow (integral_nonneg (fun _ => sq_nonneg _)) hp.ne'

theorem zeroth (hg : ContDiff ℝ ∞ g) :
    nrm (bump g) 0 ^ 2 = energy 2 g ^ 2 := by
  rw [sq_nrm (f := bump g) (smooth hg hg)]
  simp only [D,norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs,bump]
  rw [sq_prod,sq]

theorem gradient (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    nrm (bump g) 1 ^ 2 = 2 * energy 2 g * energy 2 (deriv g) := by
  have hc := hg.continuous
  have hd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  rw [sq_nrm (f := bump g) (smooth hg hg)]
  simp only [first hg]
  rw [integral_add (prod_sq_int hd hs.deriv hc hs) (prod_sq_int hc hs hd hs.deriv),
    sq_prod,sq_prod]
  ring

theorem curvature (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    nrm (bump g) 2 ^ 2 + energy 2 (margin g)^2 ≤
    2 * energy 2 g * energy 2 (deriv (deriv g)) + 2 * energy 2 (deriv g)^2 := by
  have hc := hg.continuous
  have h1 := (contDiff_infty_iff_deriv.mp hg).2
  have hd := h1.continuous
  have he := (contDiff_infty_iff_deriv.mp h1).2.continuous
  have hm := margin_cont hg
  have hk := margin_support hs
  have A := integrable_sq (cont (smooth hg hg) 2) (supp (compact hs hs) 2)
  have B := prod_sq_int hm hk hm hk
  have C := prod_sq_int he hs.deriv.deriv hc hs
  have F := (prod_sq_int hd hs.deriv hd hs.deriv).const_mul 2
  have G := prod_sq_int hc hs he hs.deriv.deriv
  have H := integral_mono (A.add B) ((C.add F).add G) (second hg)
  rw [integral_add' A B,integral_add' (C.add F) G,integral_add' C F,integral_const_mul,
    sq_prod,sq_prod,sq_prod,sq_prod] at H
  rw [sq_nrm (f := bump g) (smooth hg hg)]
  unfold bump
  linarith only [H]

end Plane
