import Mathlib

namespace MO314793

open MeasureTheory Set Real BoundedContinuousFunction

private theorem unitInterval_measure_ext
    {μ ν : Measure (Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x, (x : ℝ) ^ n ∂μ) = ∫ x, (x : ℝ) ^ n ∂ν) : μ = ν := by
  let S := Icc (0 : ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PolishSpace S := (isClosed_Icc (α := ℝ) (a := 0) (b := 1)).polishSpace
  let A : StarSubalgebra ℝ C(S, ℝ) :=
    { polynomialFunctions S with
      star_mem' := fun {f} hf => by
        have he : star f = f := by ext x; rfl
        rwa [he] }
  let B := A.comap (toContinuousMapStarₐ ℝ)
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := B)
  · refine Subalgebra.separatesPoints_monotone ?_ (polynomialFunctions_separatesPoints S)
    intro f hf
    let g := mkOfCompact f
    have hg : toContinuousMapStarₐ ℝ g = f := by ext x; rfl
    exact StarSubalgebra.mem_map.mpr ⟨g, by change toContinuousMapStarₐ ℝ g ∈ A; rwa [hg], hg⟩
  · intro g hg
    change toContinuousMapStarₐ ℝ g ∈ polynomialFunctions S at hg
    rw [← SetLike.mem_coe, polynomialFunctions_coe] at hg
    obtain ⟨p, hp⟩ := hg
    have he (x : S) : g x = p.eval (x : ℝ) := congrArg (fun f : C(S, ℝ) => f x) hp.symm
    have hi (n : ℕ) (ρ : Measure S) [IsFiniteMeasure ρ] :
        Integrable (fun x : S => (x : ℝ) ^ n) ρ :=
      (mkOfCompact (⟨_, continuous_subtype_val.pow n⟩ : C(S, ℝ))).integrable (μ := ρ)
    simp_rw [he, Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul, integral_const_mul, h]
    · intro n _
      exact (hi n ν).const_mul _
    · intro n _
      exact (hi n μ).const_mul _

theorem measure_eq_of_laplace_nat
    {μ ν : Measure (Ici (0 : ℝ))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t, exp (-(n * (t : ℝ))) ∂μ) =
      ∫ t, exp (-(n * (t : ℝ))) ∂ν) : μ = ν := by
  let f : Ici (0 : ℝ) → Icc (0 : ℝ) 1 :=
    fun t => ⟨exp (-(t : ℝ)), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr t.property)⟩
  have hc : Continuous f := (continuous_exp.comp continuous_subtype_val.neg).subtype_mk _
  have : PolishSpace (Ici (0 : ℝ)) := (isClosed_Ici (a := (0 : ℝ))).polishSpace
  have hf : MeasurableEmbedding f :=
    hc.measurableEmbedding fun x y hxy =>
      Subtype.ext (neg_injective (exp_injective (congrArg Subtype.val hxy)))
  apply hf.map_injective
  apply unitInterval_measure_ext
  intro n
  have hm : Measurable (fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) :=
    (continuous_subtype_val.pow n).measurable
  rw [integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable]
  simpa only [f, ← exp_nat_mul, mul_neg] using h n

theorem restrict_Ici_eq_of_laplace_nat {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t in Ici 0, exp (-(n * t)) ∂μ) =
      ∫ t in Ici 0, exp (-(n * t)) ∂ν) :
    μ.restrict (Ici 0) = ν.restrict (Ici 0) := by
  let f : Ici (0 : ℝ) → ℝ := Subtype.val
  have he : μ.comap f = ν.comap f := by
    apply measure_eq_of_laplace_nat
    intro n
    exact (integral_subtype_comap (μ := μ) measurableSet_Ici
      (fun t => exp (-(n * t)))).trans ((h n).trans
        (integral_subtype_comap (μ := ν) measurableSet_Ici (fun t => exp (-(n * t)))).symm)
  simpa only [f, map_comap_subtype_coe measurableSet_Ici] using congrArg (Measure.map f) he

theorem restrict_Ioi_eq_of_laplace_nat {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t in Ioi 0, exp (-(n * t)) ∂μ) =
      ∫ t in Ioi 0, exp (-(n * t)) ∂ν) :
    μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  have hr (ρ : Measure ℝ) :
      (ρ.restrict (Ioi 0)).restrict (Ici 0) = ρ.restrict (Ioi 0) := by
    rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr Ioi_subset_Ici_self]
  have he := restrict_Ici_eq_of_laplace_nat
    (μ := μ.restrict (Ioi 0)) (ν := ν.restrict (Ioi 0)) (fun n => by
      simpa only [hr] using h n)
  simpa only [hr] using he

end MO314793
