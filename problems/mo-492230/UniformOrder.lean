import Mathlib.Data.Fin.Tuple.Sort

namespace MO492230

open MeasureTheory Set
open scoped ENNReal

noncomputable def sortedCuts {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ := x ∘ Tuple.sort x

theorem ofFn_sortedCuts {m : ℕ} (x : Fin m → ℝ) :
    List.ofFn (sortedCuts x) = (List.ofFn x).mergeSort := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
  · exact (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
  · exact sorted_real_mergeSort _
  · exact ((Tuple.sort x).ofFn_comp_perm x).trans (List.mergeSort_perm _ _).symm

private theorem measurable_permCoordinates {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Measurable (fun x : Fin m → ℝ => x ∘ σ) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)

theorem measurable_sortedCuts {m : ℕ} : Measurable (@sortedCuts m) := by
  intro s hs
  have he : sortedCuts ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin m),
        {x : Fin m → ℝ | Monotone (x ∘ σ)} ∩ (fun x : Fin m → ℝ => x ∘ σ) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨Tuple.sort x, Tuple.monotone_sort x, h⟩
    · rintro ⟨σ, hm, hs⟩
      change x ∘ Tuple.sort x ∈ s
      exact Tuple.unique_monotone hm (Tuple.monotone_sort x) ▸ hs
  rw [he]
  apply MeasurableSet.iUnion
  intro σ
  refine MeasurableSet.inter ?_ (measurable_permCoordinates σ hs)
  have he' : {x : Fin m → ℝ | Monotone (x ∘ σ)} =
      ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≤ j, {x : Fin m → ℝ | x (σ i) ≤ x (σ j)} := by
    ext x
    simp [Monotone, Function.comp_apply]
  rw [he']
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le
      (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

private theorem ae_unitLaw_open : ∀ᵐ x ∂unitLaw, x ∈ Ioo (0 : ℝ) 1 := by
  rw [unitLaw, ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ico]
  exact ae_restrict_mem measurableSet_Ioo

private theorem ae_unitCoordinates_open (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => unitLaw) i).ae ae_unitLaw_open

private instance : NullSingletonClass unitLaw := by
  unfold unitLaw
  infer_instance

private theorem ae_coordinates_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), x i ≠ x j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) j
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (m+1) => unitLaw)
        (unitLaw.prod (Measure.pi fun _ : Fin m => unitLaw)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => unitLaw) j
    have ha : ∀ᵐ p ∂(unitLaw.prod (Measure.pi fun _ : Fin m => unitLaw)), p.2 k ≠ p.1 := by
      rw [ae_iff]
      simp only [not_not]
      have hs : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 k = p.1} :=
        measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_fst
      rw [Measure.prod_apply hs]
      have hz (x : ℝ) : (Measure.pi fun _ : Fin m => unitLaw) {y | y k = x} = 0 :=
        Measure.pi_hyperplane (fun _ : Fin m => unitLaw) k x
      change (∫⁻ x, (Measure.pi fun _ : Fin m => unitLaw) {y | y k = x} ∂unitLaw) = 0
      simp only [hz, lintegral_zero]
    exact he.quasiMeasurePreserving.ae ha

private theorem ae_injective_unitCoordinates (m : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), Function.Injective x := by
  have hn : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => unitLaw), ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ae_coordinates_ne h).mono fun _ hn _ => hn
  exact hn.mono fun _ hx i j h => by
    by_contra hn
    exact hx i j hn h

private theorem measurablePreserving_perm_unitCoordinates {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun x : Fin m → ℝ => x ∘ σ)
      (Measure.pi fun _ : Fin m => unitLaw) (Measure.pi fun _ : Fin m => unitLaw) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => unitLaw) σ.symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm : _ → _) =
      (fun x : Fin m → ℝ => x ∘ σ) := by
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [← he]
  exact h

private theorem sort_strict_of_injective {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    StrictMono (sortedCuts x) := by
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

private theorem sort_perm_unique_strict {m : ℕ} {x : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hs : StrictMono (x ∘ σ)) : σ = Tuple.sort x :=
  Tuple.eq_sort_iff.mpr ⟨hs.monotone, fun _ _ h he => (hs h).ne he |>.elim⟩

/-- Sorting uniform coordinates gives factorial times Lebesgue measure
on the strict order chamber. -/
theorem sortedCuts_law (m : ℕ) :
    (Measure.pi fun _ : Fin m => unitLaw).map sortedCuts =
      (m.factorial : ℝ≥0∞) • volume.restrict (cutChamber m 1) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => unitLaw
  ext s hs
  rw [Measure.map_apply measurable_sortedCuts hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  let V := s ∩ cutChamber m 1
  let A := fun σ : Equiv.Perm (Fin m) => (fun x : Fin m → ℝ => x ∘ σ) ⁻¹' V
  have hV : MeasurableSet V := hs.inter (measurableSet_cutChamber m 1)
  have hA (σ : Equiv.Perm (Fin m)) : MeasurableSet (A σ) :=
    measurable_permCoordinates σ hV
  have hd : Pairwise (fun σ τ => Disjoint (A σ) (A τ)) := by
    intro σ τ hστ
    rw [Set.disjoint_left]
    intro x hσ hτ
    change x ∘ σ ∈ V at hσ
    change x ∘ τ ∈ V at hτ
    exact hστ ((sort_perm_unique_strict hσ.2.2).trans (sort_perm_unique_strict hτ.2.2).symm)
  have he : (sortedCuts ⁻¹' s) =ᵐ[μ] ⋃ σ, A σ := by
    filter_upwards [ae_injective_unitCoordinates m, ae_unitCoordinates_open m] with x hxi hx
    apply propext
    change sortedCuts x ∈ s ↔ x ∈ ⋃ σ, A σ
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨Tuple.sort x, h, ⟨fun i => hx _, sort_strict_of_injective hxi⟩⟩
    · rintro ⟨σ, hσ⟩
      change x ∘ σ ∈ V at hσ
      change x ∘ Tuple.sort x ∈ s
      exact (Tuple.unique_monotone hσ.2.2.monotone (Tuple.monotone_sort x)) ▸ hσ.1
  change μ (sortedCuts ⁻¹' s) = _
  rw [measure_congr he, measure_iUnion hd hA]
  have hcalc (σ : Equiv.Perm (Fin m)) : μ (A σ) = volume V := by
    rw [(measurablePreserving_perm_unitCoordinates σ).measure_preimage hV.nullMeasurableSet]
    unfold unitLaw
    rw [← Measure.restrict_pi_pi (fun _ : Fin m => (volume : Measure ℝ)),
      Measure.restrict_apply hV]
    change volume (V ∩ Set.univ.pi (fun _ : Fin m => Ico (0 : ℝ) 1)) = volume V
    rw [inter_eq_left.mpr]
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    exact ⟨(hx.2.1 i).1.le, (hx.2.1 i).2⟩
  simp_rw [hcalc]
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

def spacingsOfCuts {m : ℕ} (x : Fin m → ℝ) (i : Fin (m+1)) : ℝ :=
  spacing (paddedCut (List.ofFn x)) i

private theorem paddedCut_internal {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    paddedCut (List.ofFn x) i.castSucc.succ = x i := by
  change (((List.ofFn x) ++ [1])[i.val]?).getD 0 = x i
  have hi : i.val < (List.ofFn x).length := by simp
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, List.getElem_ofFn]
  rfl

private theorem measurable_paddedCut {m : ℕ} (i : Fin (m+2)) :
    Measurable (fun x : Fin m → ℝ => paddedCut (List.ofFn x) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [paddedCut_first] using measurable_const
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · have he (x : Fin m → ℝ) : paddedCut (List.ofFn x) (Fin.last m).succ = 1 :=
        paddedCut_last _ (by simp)
      simp only [he]
      exact measurable_const
    · simpa only [paddedCut_internal] using measurable_pi_apply k

theorem measurable_spacingsOfCuts {m : ℕ} : Measurable (@spacingsOfCuts m) :=
  measurable_pi_lambda _ fun i => (measurable_paddedCut i.succ).sub (measurable_paddedCut i.castSucc)

noncomputable def normalizedEnergies {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  x i / ∑ j, x j

theorem measurable_normalizedEnergies {m : ℕ} : Measurable (@normalizedEnergies m) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)

private theorem paddedCut_normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : (∑ j, x j) ≠ 0) (i : Fin (m+1)) :
    paddedCut (List.ofFn (normalizedExpCuts x)) i.succ =
      prefixEquiv (m+1) x i / ∑ j, x j := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl, paddedCut_last _ (by simp),
      prefixEquiv_last, div_self hx]
  · rw [paddedCut_internal]
    change prefixEquiv (m+1) x j.castSucc / prefixEquiv (m+1) x (Fin.last m) = _
    rw [prefixEquiv_last]

theorem spacings_normalizedExpCuts {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : (∑ j, x j) ≠ 0) :
    spacingsOfCuts (normalizedExpCuts x) = normalizedEnergies x := by
  funext i
  unfold spacingsOfCuts spacing normalizedEnergies
  rw [paddedCut_normalizedExpCuts _ hx]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show (0 : Fin (m+1)).castSucc = 0 from rfl, paddedCut_first, sub_zero, prefixEquiv_zero]
  · rw [show j.succ.castSucc = j.castSucc.succ from rfl,
      paddedCut_normalizedExpCuts _ hx, prefixEquiv_step, add_div, add_sub_cancel_left]

/-- The spacings of independent uniform cuts are distributed as the
normalized independent exponential energies. -/
theorem uniformSpacings_law (m : ℕ) :
    (Measure.pi fun _ : Fin m => unitLaw).map (spacingsOfCuts ∘ sortedCuts) =
      (Measure.pi fun _ : Fin (m+1) => ProbabilityTheory.expMeasure 1).map normalizedEnergies := by
  let μ := Measure.pi fun _ : Fin (m+1) => ProbabilityTheory.expMeasure 1
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [← Measure.map_map measurable_spacingsOfCuts measurable_sortedCuts, sortedCuts_law,
    ← normalizedExpCuts_law, Measure.map_map measurable_spacingsOfCuts measurable_normalizedExpCuts]
  apply Measure.map_congr
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) =>
      ProbabilityTheory.expMeasure 1) i).ae ae_exp_positive
  filter_upwards [hpos] with x hx
  exact spacings_normalizedExpCuts _ (ne_of_gt (Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty))

end MO492230
