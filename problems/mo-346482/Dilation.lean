import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra

namespace OMA.MO346482

open Filter Set
open scoped Topology

private def asContinuousMap {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) :
    C(X, X) := ⟨h, h.continuous⟩

private noncomputable def shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (n : ℕ) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹
    (inv_ne_zero (by positivity))).trans (Homeomorph.addRight a)

private theorem map_refl_eq_zero {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    (f : (X ≃ₜ X) → V) (hf : ∀ a b, f (a.trans b) = f a + f b) :
    f (Homeomorph.refl X) = 0 := by
  have hh := hf (Homeomorph.refl X) (Homeomorph.refl X)
  have hId : (Homeomorph.refl X).trans (Homeomorph.refl X) = Homeomorph.refl X := by
    ext x
    rfl
  rw [hId] at hh
  exact add_left_cancel (hh.symm.trans (add_zero _).symm)

/-- Conjugate into the fixed ball on each compact set, then use continuity. -/
theorem eq_zero_of_fixes_ball {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    (f : (E ≃ₜ E) → V)
    (hc : @Continuous _ _ (TopologicalSpace.induced asContinuousMap inferInstance) _ f)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (h : E ≃ₜ E) (a : E) (r : ℝ) (hr : 0 < r)
    (hfix : ∀ x ∈ Metric.ball a r, h x = x) : f h = 0 := by
  let : TopologicalSpace (E ≃ₜ E) := TopologicalSpace.induced asContinuousMap inferInstance
  let g (n : ℕ) := ((shrink a n).trans h).trans (shrink a n).symm
  have hrefl := map_refl_eq_zero f hf
  have hg (n : ℕ) : f (g n) = f h := by
    have hs : f (shrink a n) + f (shrink a n).symm = 0 := by
      rw [← hf, Homeomorph.self_trans_symm, hrefl]
    rw [show g n = ((shrink a n).trans h).trans (shrink a n).symm from rfl, hf, hf]
    rw [add_comm (f (shrink a n)) (f h), add_assoc, hs, add_zero]
  have ht : Tendsto (asContinuousMap ∘ g) atTop (𝓝 (asContinuousMap (Homeomorph.refl E))) := by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U _ hU
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt (M / r)
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn x hx
    have hn' : M / r < (n : ℝ) + 1 := by
      have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx' : shrink a n x ∈ Metric.ball a r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖((n : ℝ) + 1)⁻¹ • x + a - a‖ < r
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        ← div_eq_inv_mul, div_lt_iff₀ hpos]
      exact (hM x hx).trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hr).mp hn')
    change ((shrink a n).symm (h (shrink a n x))) ∈ U
    rw [hfix _ hx', Homeomorph.symm_apply_apply]
    exact hU hx
  have ht' : Tendsto g atTop (𝓝 (Homeomorph.refl E)) := by
    rw [nhds_induced, tendsto_comap_iff]
    exact ht
  have hh : Tendsto (fun _ : ℕ => f h) atTop (𝓝 (f (Homeomorph.refl E))) := by
    have hconst : f ∘ g = (fun _ : ℕ => f h) := funext hg
    rw [← hconst]
    exact hc.continuousAt.tendsto.comp ht'
  exact (tendsto_nhds_unique tendsto_const_nhds hh).trans hrefl

theorem eq_zero_of_open_fixed_factorization {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    (f : (E ≃ₜ E) → V)
    (hc : @Continuous _ _ (TopologicalSpace.induced asContinuousMap inferInstance) _ f)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (factors : List (E ≃ₜ E))
    (hfix : ∀ h ∈ factors, ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) :
    f (factors.foldr Homeomorph.trans (Homeomorph.refl E)) = 0 := by
  induction factors with
  | nil => exact map_refl_eq_zero f hf
  | cons h tail ih =>
    obtain ⟨U, hU, ⟨a, ha⟩, hfixed⟩ := hfix h (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
    have hh := eq_zero_of_fixes_ball f hc hf h a r hr (fun x hx => hfixed x (hball hx))
    rw [List.foldr_cons, hf, hh, ih (fun g hg => hfix g (List.mem_cons_of_mem h hg)), zero_add]

end OMA.MO346482
