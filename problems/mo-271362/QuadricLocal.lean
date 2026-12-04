import Charts
import Nonprincipal

namespace MO271362

open MvPolynomial

/-- The quadric parametrization by the four products of two pairs of variables. -/
noncomputable def quadricToAmbient : Quadric ℚ →ₐ[ℚ] Ambient := by
  let eval : Coordinates ℚ →ₐ[ℚ] Ambient :=
    aeval ![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3]
  refine Ideal.Quotient.liftₐ (quadricIdeal ℚ) eval ?_
  have h : quadricIdeal ℚ ≤ RingHom.ker (eval : Coordinates ℚ →+* Ambient) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (X 0 * X 3 - X 1 * X 2) = 0
    simp [eval]
    ring
  exact fun r hr => h hr

@[simp] theorem quadricToAmbient_coordinate (i : Fin 4) :
    quadricToAmbient (quadricCoordinate ℚ i) =
      (![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3] : Fin 4 → Ambient) i :=
  aeval_X _ i

theorem scale_quadricToAmbient : scale.comp quadricToAmbient = quadricToAmbient := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change scale (quadricToAmbient (quadricCoordinate ℚ i)) =
    quadricToAmbient (quadricCoordinate ℚ i)
  rw [quadricToAmbient_coordinate]
  fin_cases i <;> apply scale_quadric_coordinates <;> decide

theorem quadricChartA_ambient :
    quadricToAmbient (quadricChartA ℚ) = X 0 * divisorEquation := by
  simp [quadricChartA, chartA]
  exact chartA_image (X 0) (X 1) (X 2) (X 3)

theorem quadricChartB_ambient :
    quadricToAmbient (quadricChartB ℚ) = X 1 * divisorEquation := by
  simp [quadricChartB, chartB]
  exact chartB_image (X 0) (X 1) (X 2) (X 3)

/-- The pullbacks of the two quadric chart equations cut out precisely
the complement of the divisor, in any target ring. -/
theorem chart_products_basicOpen {R : Type*} [CommRing R] (a b c d f : R)
    (hf : f = a * d ^ 2 - b * c ^ 2) :
    PrimeSpectrum.basicOpen (a * f) ⊔ PrimeSpectrum.basicOpen (b * f) =
      PrimeSpectrum.basicOpen f := by
  apply SetLike.ext
  intro p
  simp only [TopologicalSpace.Opens.mem_sup, PrimeSpectrum.mem_basicOpen,
    p.isPrime.mul_mem_iff_mem_or_mem, not_or]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro hn
    by_cases ha : a ∈ p.asIdeal
    · right
      refine ⟨?_, hn⟩
      intro hb
      exact hn (hf.symm ▸ p.asIdeal.sub_mem (p.asIdeal.mul_mem_right _ ha)
        (p.asIdeal.mul_mem_right _ hb))
    · exact Or.inl ⟨ha, hn⟩

end MO271362
