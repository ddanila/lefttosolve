import Frequency
open MeasureTheory Set Real Filter
open scoped ContDiff Topology InnerProductSpace
noncomputable section
namespace Tilt
open Plane ExactMidpoint OMA.S_mo_449366_c2

variable {K B j m : ℕ} {t : ℝ}

def area := period^2/2

theorem area_pos : 0 < area := half_pos (sq_pos_of_pos per_pos)

def integrand (K B : ℕ) (t : ℝ) (m : ℕ) (z : ℝ × ℝ) := density K B t m z.1 z.2
def model (K B : ℕ) (t : ℝ) (m : ℕ) (c : ℝ) (z : ℝ × ℝ) :=
  quad c (mainWave K m z.1) (sideWave B t m z.1 z.2)
def mass (K B : ℕ) (t : ℝ) (m : ℕ) := ∫ z, integrand K B t m z ∂V.prod V

theorem square_int {u : ℝ × ℝ → ℝ} (h : Continuous u) :
    Integrable u (V.prod V) := by
  unfold V
  rw [Measure.prod_restrict]
  have hi : IntegrableOn u (Icc (0,0) (period,period)) (volume.prod volume) :=
    h.integrableOn_Icc
  exact hi.mono_set fun _ hx => ⟨⟨hx.1.1.le,hx.2.1.le⟩,hx.1.2,hx.2.2⟩

theorem good_model (K B : ℕ) (t : ℝ) (m : ℕ) (c : ℝ) :
    Integrable (model K B t m c) (V.prod V) := by
  apply square_int
  unfold model mainWave sideWave quad
  fun_prop

theorem good_wave (K B : ℕ) (t : ℝ) (m : ℕ) :
    Integrable (integrand K B t m) (V.prod V) := square_int (dens_cont K B t m)

theorem model_int (hK : 0 < K) (hB : 0 < B) (t : ℝ) (m : ℕ) (c : ℝ) :
    (∫ z, model K B t m c z ∂V.prod V) =
      area*((K:ℝ)^(2*m) + (1+c)*t^2) := by
  rw [integral_prod _ (good_model K B t m c)]
  have he (x : ℝ) : (∫ y, model K B t m c (x,y) ∂V) =
      period*((mainWave K m x)^2+(1+c)*t^2/2) := by
    unfold V
    rw [← intervalIntegral.integral_of_le per_pos.le]
    exact side_mean hB x t m c (mainWave K m x)
  simp only [he]
  have hh : Continuous (fun x => (mainWave K m x)^2) := by unfold mainWave; fun_prop
  unfold V
  rw [← intervalIntegral.integral_of_le per_pos.le,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hh.intervalIntegrable _ _) intervalIntegrable_const,
    main_mean hK,intervalIntegral.integral_const,smul_eq_mul,area]
  ring

theorem mass_zero (hK : 0 < K) (hB : 0 < B) (t : ℝ) :
    mass K B t 0 = area*(1+t^2) := by
  have he : integrand K B t 0 = model K B t 0 0 := by
    funext z
    simp only [integrand,density,D,norm_iteratedFDeriv_zero,Real.norm_eq_abs,sq_abs,
      waves,Pi.add_apply,Function.comp_apply,sound,model,quad,mainWave,sideWave,
      L_apply,phase,Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    rfl
  rw [mass,he,model_int hK hB]
  simp

theorem mass_lo (hK : 0 < K) (hB : 0 < B) (ht : 0 ≤ t) (hj : 0 < j) :
    area*((K:ℝ)^(2*j) + (1+(B:ℝ)^2)*t^2) ≤ mass K B t j := by
  rw [← model_int hK hB,mass]
  apply integral_mono (good_model _ _ _ _ _) (good_wave _ _ _ _)
  intro z
  have h := (sandwich (K := K) (by positivity : 0 ≤ (B:ℝ)) ht hj z.1 z.2).1
  rwa [mul_pow] at h

theorem volume_v : V.real univ = period := by
  rw [measureReal_def,V,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal per_pos.le]

def excess (K B m : ℕ) (t : ℝ) := period * ∫ x, exc K B m t x ∂V

theorem mass_hi (hK : 0 < K) (hB : 0 < B) (ht : 0 ≤ t) (hm : 0 < m) :
    mass K B t m ≤ area*((K:ℝ)^(2*m) + (1+9*(cost B m)^2)*t^2) +
      excess K B m t * t^2 := by
  let c := 9*(cost B m)^2
  have hi := ((exc_integrable K B m t).comp_fst V).mul_const (t^2)
  have he : integrand K B t m ≤ (model K B t m c) +
      (fun z : ℝ × ℝ => exc K B m t z.1 * t^2) := by
    intro z
    have hh := (sandwich (K := K) (by positivity : 0 ≤ (B:ℝ)) ht hm z.1 z.2).2
    rw [Pi.add_apply,exc]
    split_ifs with h
    · rw [if_pos h] at hh
      exact hh
    · rw [if_neg h] at hh
      rw [zero_mul]
      exact hh
  have H := integral_mono (good_wave _ _ _ _) ((good_model K B t m c).add hi) he
  rw [integral_add' (good_model _ _ _ _ _) hi,model_int hK hB,integral_mul_const,
    integral_fun_fst,volume_v,smul_eq_mul] at H
  exact H

theorem eventual_hi (hK : 0 < K) (hB : 0 < B) (hm : 0 < m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), mass K B t m ≤
      area*((K:ℝ)^(2*m)+(2+9*(cost B m)^2)*t^2) := by
  have hz : Tendsto (excess K B m) (𝓝 0) (𝓝 0) := by
    unfold excess
    simpa only [mul_zero] using (exceptional hK B m).const_mul period
  have h := hz.eventually (gt_mem_nhds area_pos)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds h] with t ht he
  have hw := mass_hi hK hB (show 0 < t from ht).le hm
  linarith only [hw,mul_le_mul_of_nonneg_right (show excess K B m t < area from he).le (sq_nonneg t)]

end Tilt
