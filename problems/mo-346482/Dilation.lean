import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.IntermediateValue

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

private theorem map_conjugate {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    (f : (X ≃ₜ X) → V) (hf : ∀ a b, f (a.trans b) = f a + f b)
    (g h : X ≃ₜ X) : f ((g.trans h).trans g.symm) = f h := by
  have hh : f g + f g.symm = 0 := by
    rw [← hf, Homeomorph.self_trans_symm, map_refl_eq_zero f hf]
  rw [hf, hf, add_comm (f g), add_assoc, hh, add_zero]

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
  have hg (n : ℕ) : f (g n) = f h := map_conjugate f hf (shrink a n) h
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

private noncomputable def lowerHalf (h : ℝ ≃ₜ ℝ) (h0 : h 0 = 0)
    (hm : StrictMono h) : ℝ ≃ₜ ℝ where
  toFun x := if x ≤ 0 then h x else x
  invFun x := if x ≤ 0 then h.symm x else x
  left_inv x := by
    by_cases hx : x ≤ 0
    · have hsign : h x ≤ 0 := h0 ▸ hm.monotone hx
      simp [hx, hsign]
    · simp [hx]
  right_inv x := by
    by_cases hx : x ≤ 0
    · have hsign : h.symm x ≤ 0 := by
        apply hm.le_iff_le.mp
        simpa [h0] using hx
      simp [hx, hsign]
    · simp [hx]
  continuous_toFun := h.continuous.if_le continuous_id continuous_id continuous_const
    (fun x hx => hx.symm ▸ h0)
  continuous_invFun := h.symm.continuous.if_le continuous_id continuous_id continuous_const
    (fun x hx => hx.symm ▸ h.symm_apply_eq.mpr h0.symm)

theorem eq_zero_of_translation {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V]
    (f : (E ≃ₜ E) → V) (hf : ∀ a b, f (a.trans b) = f a + f b) (a : E) :
    f (Homeomorph.addRight a) = 0 := by
  let scale : E ≃ₜ E := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have he : ((scale.symm.trans (Homeomorph.addRight a)).trans scale) =
      (Homeomorph.addRight a).trans (Homeomorph.addRight a) := by
    ext x
    change (2 : ℝ) • ((2 : ℝ)⁻¹ • x + a) = x + a + a
    rw [smul_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul, add_assoc]
  have hi := map_conjugate f hf scale.symm (Homeomorph.addRight a)
  rw [Homeomorph.symm_symm, he, hf] at hi
  exact add_left_cancel (hi.trans (add_zero _).symm)

private theorem eq_zero_of_increasing {V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    (f : (ℝ ≃ₜ ℝ) → V)
    (hc : @Continuous _ _ (TopologicalSpace.induced asContinuousMap inferInstance) _ f)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (h : ℝ ≃ₜ ℝ) (hm : StrictMono h) : f h = 0 := by
  let g := h.trans (Homeomorph.addRight (-h 0))
  have hg0 : g 0 = 0 := add_neg_cancel (h 0)
  have hgm : StrictMono g := by
    intro x y hxy
    change h x + -h 0 < h y + -h 0
    linarith [hm hxy]
  let left := lowerHalf g hg0 hgm
  have hleft : f left = 0 := by
    apply eq_zero_of_fixes_ball f hc hf left 1 1 one_pos
    intro x hx
    have hx' : ¬ x ≤ 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith [hx.1]
    exact if_neg hx'
  have hright : f (g.trans left.symm) = 0 := by
    apply eq_zero_of_fixes_ball f hc hf (g.trans left.symm) (-1) 1 one_pos
    intro x hx
    have hx' : x ≤ 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith [hx.2]
    have hxe : left x = g x := if_pos hx'
    change left.symm (g x) = x
    rw [← hxe, Homeomorph.symm_apply_apply]
  have hinv : f left.symm = 0 := by
    have he := hf left left.symm
    rw [Homeomorph.self_trans_symm, map_refl_eq_zero f hf, hleft, zero_add] at he
    exact he.symm
  rw [hf, hinv, add_zero] at hright
  rwa [show g = h.trans (Homeomorph.addRight (-h 0)) from rfl, hf,
    eq_zero_of_translation f hf, add_zero] at hright

/-- On the line, every continuous additive map with real-module values is zero. -/
theorem eq_zero_on_real_homeomorphisms {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    (f : (ℝ ≃ₜ ℝ) → V)
    (hc : @Continuous _ _ (TopologicalSpace.induced asContinuousMap inferInstance) _ f)
    (hf : ∀ a b, f (a.trans b) = f a + f b)
    (h : ℝ ≃ₜ ℝ) : f h = 0 := by
  rcases h.continuous.strictMono_of_inj h.injective with hm | ha
  · exact eq_zero_of_increasing f hc hf h hm
  · have hs : StrictMono (h.trans h) := fun _ _ hxy => ha (ha hxy)
    have hz := eq_zero_of_increasing f hc hf (h.trans h) hs
    rw [hf, ← two_smul ℝ] at hz
    calc
      f h = (1 : ℝ) • f h := (one_smul ℝ _).symm
      _ = ((2 : ℝ)⁻¹ * 2) • f h := by rw [inv_mul_cancel₀ two_ne_zero]
      _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • f h) := mul_smul _ _ _
      _ = 0 := by rw [hz, smul_zero]

end OMA.MO346482
