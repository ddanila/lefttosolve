import OMAStatements.S_mo_484262

open MeasureTheory Set Filter
open scoped Topology

namespace MO484262

noncomputable def drift (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

noncomputable def flow (x t : ℝ) : ℝ := if 0 ≤ x then x + max 0 t else x

def Solves (x : ℝ) (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ (∀ t < 0, u t = x) ∧
    ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, drift (u s)

theorem measurable_drift : Measurable drift :=
  measurable_const.ite measurableSet_Ici measurable_const

theorem drift_nonneg (x : ℝ) : 0 ≤ drift x := by
  unfold drift
  split <;> norm_num

theorem drift_le_one (x : ℝ) : drift x ≤ 1 := by
  unfold drift
  split <;> norm_num

theorem intervalIntegrable_drift {u : ℝ → ℝ} (hu : Continuous u) (s t : ℝ) :
    IntervalIntegrable (fun r => drift (u r)) volume s t := by
  rw [intervalIntegrable_iff]
  have hi : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s t := intervalIntegrable_const
  have hh := (intervalIntegrable_iff.mp hi).indicator (hu.measurable (measurableSet_Ici (a := (0 : ℝ))))
  convert hh using 1
  funext r
  simp [drift, Set.indicator]

theorem flow_solves (x : ℝ) : Solves x (flow x) := by
  by_cases hx : 0 ≤ x
  · have hf : flow x = fun t => x + max 0 t := by
      funext t
      simp [flow, hx]
    rw [hf]
    refine ⟨by fun_prop, fun t ht => by simp [max_eq_left ht.le], ?_⟩
    intro t ht
    have hi : (∫ s in (0 : ℝ)..t, drift (x + max 0 s)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp [drift, add_nonneg hx (le_max_left _ _)]
    rw [hi]
    simp [max_eq_right ht]
  · have hf : flow x = fun _ => x := by
      funext t
      simp [flow, hx]
    rw [hf]
    exact ⟨continuous_const, fun _ _ => rfl, fun t _ => by simp [drift, hx]⟩

theorem unique_flow {x : ℝ} {u : ℝ → ℝ} (hu : Solves x u) : u = flow x := by
  obtain ⟨hc, hneg, he⟩ := hu
  have hu0 : u 0 = x := by simpa using he 0 le_rfl
  have hm : MonotoneOn u (Ici 0) := by
    intro s hs t ht hst
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_drift hc 0 s) (intervalIntegrable_drift hc s t)
    have hpos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst
      (fun r => drift_nonneg (u r))
    linarith [he s hs, he t ht]
  by_cases hx : 0 ≤ x
  · funext t
    by_cases ht : 0 ≤ t
    · have hi : (∫ s in (0 : ℝ)..t, drift (u s)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        have hms : u 0 ≤ u s := hm (show (0 : ℝ) ∈ Ici 0 by simp) hs.1 hs.1
        rw [hu0] at hms
        have hxs : 0 ≤ u s := hx.trans hms
        simp [drift, hxs]
      rw [he t ht, hi]
      simp [flow, hx, max_eq_right ht]
    · rw [hneg t (lt_of_not_ge ht)]
      simp [flow, hx, max_eq_left (le_of_not_ge ht)]
  · have hneg_eq : {t : ℝ | u t < 0} = {t : ℝ | u t = x} := by
      ext t
      constructor
      · intro ht
        change u t < 0 at ht
        by_cases ht0 : 0 ≤ t
        · have hi : (∫ s in (0 : ℝ)..t, drift (u s)) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le ht0] at hs
            have hst := (hm hs.1 ht0 hs.2).trans_lt ht
            simp [drift, not_le.mpr hst]
          change u t = x
          rw [he t ht0, hi]
          simp
        · exact hneg t (lt_of_not_ge ht0)
      · intro ht
        change u t = x at ht
        simpa [ht] using lt_of_not_ge hx
    have hclopen : IsClopen {t : ℝ | u t < 0} :=
      ⟨hneg_eq.symm ▸ isClosed_eq hc continuous_const, isOpen_lt hc continuous_const⟩
    have hall := hclopen.eq_univ ⟨0, by simpa [hu0] using lt_of_not_ge hx⟩
    funext t
    have ht : t ∈ {s : ℝ | u s = x} := by rw [← hneg_eq, hall]; trivial
    simpa [flow, hx] using ht

end MO484262

open MO484262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484262.main) := by
  intro h
  have hex (x : ℝ) : ∃! u, Solves x u :=
    ⟨flow x, flow_solves x, fun _ => unique_flow⟩
  have hm (t : ℝ) : Measurable (fun x => flow x t) :=
    (measurable_id.add_const _).ite measurableSet_Ici measurable_id
  let xn (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))
  have hxn (n : ℕ) : xn n < 0 := by
    exact neg_neg_of_pos (by positivity)
  have hxlim : Tendsto xn atTop (𝓝 0) := by
    simpa [xn] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  let μn (n : ℕ) := Measure.dirac (xn n)
  let μ := Measure.dirac (0 : ℝ)
  have hc (f : BoundedContinuousFunction ℝ ℝ) :
      Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simp only [μn, μ, integral_dirac]
    exact f.continuous.continuousAt.tendsto.comp hxlim
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (max 0 x), by fun_prop⟩ 1 (by
      intro x y
      change dist (min 1 (max 0 x)) (min 1 (max 0 y)) ≤ 1
      rw [Real.dist_eq, abs_le]
      have hbounds (z : ℝ) : 0 ≤ min 1 (max 0 z) ∧ min 1 (max 0 z) ≤ 1 :=
        ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
      constructor <;> linarith [(hbounds x).1, (hbounds x).2, (hbounds y).1, (hbounds y).2])
  have hbad := h drift measurable_drift (fun x => ⟨drift_nonneg x, drift_le_one x⟩)
    flow hex flow_solves hm μn μ (fun _ => inferInstance) inferInstance hc 1 zero_le_one f
  simp only [μn, μ, Measure.map_dirac' (hm 1), integral_dirac] at hbad
  have hfneg (n : ℕ) : f (flow (xn n) 1) = 0 := by
    change min 1 (max 0 (flow (xn n) 1)) = 0
    simp [flow, not_le.mpr (hxn n), max_eq_left (hxn n).le]
  have hfzero : f (flow 0 1) = 1 := by
    change min 1 (max 0 (flow 0 1)) = 1
    norm_num [flow]
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simpa only [hfneg, hfzero] using hbad
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hconst)
