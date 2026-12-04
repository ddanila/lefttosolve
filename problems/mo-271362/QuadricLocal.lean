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

instance quadricIdeal_isPrime : (quadricIdeal ℚ).IsPrime := by
  let R := MvPolynomial (Fin 3) ℚ
  have hX0 : Irreducible (X 0 : R) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv ℚ 2)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  have hX2 : Irreducible (X 2 : R) := by
    apply (MulEquiv.irreducible_iff (renameEquiv ℚ (Equiv.swap (2 : Fin 3) 0))).mp
    simpa using hX0
  have hrel : IsRelPrime (X 2 : R) (-(X 0 * X 1)) := by
    apply hX2.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    let eval : R →ₐ[ℚ] ℚ := aeval ![1, 1, 0]
    have h := congrArg eval hq
    have h0 : eval (X 0) = 1 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 0
    have h1 : eval (X 1) = 1 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 1
    have h2 : eval (X 2) = 0 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 2
    rw [map_neg, map_mul, h0, h1, map_mul, h2] at h
    norm_num at h
  have hp : Irreducible (Polynomial.C (X 2 : R) * Polynomial.X +
      Polynomial.C (-(X 0 * X 1))) :=
    Polynomial.irreducible_C_mul_X_add_C (X_ne_zero 2) hrel
  have hq : Irreducible (X 0 * X 3 - X 1 * X 2 : Coordinates ℚ) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv ℚ 3)).mp
    change Irreducible (finSuccEquiv ℚ 3
      (X 0 * X (2 : Fin 3).succ - X (0 : Fin 3).succ * X (1 : Fin 3).succ))
    simp only [map_sub, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    simpa only [map_neg, map_mul, sub_eq_add_neg, mul_comm Polynomial.X] using hp
  exact (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime

noncomputable def quadricOrigin : Quadric ℚ →+* ℚ :=
  origin.toRingHom.comp quadricToAmbient.toRingHom

noncomputable def vertexIdeal : Ideal (Quadric ℚ) := RingHom.ker quadricOrigin

instance vertexIdeal_isPrime : vertexIdeal.IsPrime := RingHom.ker_isPrime _

abbrev QuadricLocal := Localization.AtPrime vertexIdeal

noncomputable def localQuadricToAmbient : QuadricLocal →+* AmbientLocal :=
  IsLocalization.lift (M := vertexIdeal.primeCompl)
    (g := (algebraMap Ambient AmbientLocal).comp quadricToAmbient.toRingHom) fun s => by
      have hs : quadricToAmbient s.val ∈ originIdeal.primeCompl := s.property
      exact IsLocalization.map_units AmbientLocal ⟨_, hs⟩

@[simp] theorem localQuadricToAmbient_algebraMap (a : Quadric ℚ) :
    localQuadricToAmbient (algebraMap (Quadric ℚ) QuadricLocal a) =
      algebraMap Ambient AmbientLocal (quadricToAmbient a) :=
  IsLocalization.lift_eq _ a

theorem localScale_quadricToAmbient :
    localScale.comp localQuadricToAmbient = localQuadricToAmbient := by
  apply IsLocalization.ringHom_ext vertexIdeal.primeCompl
  apply RingHom.ext
  intro a
  change localScale (localQuadricToAmbient (algebraMap (Quadric ℚ) QuadricLocal a)) =
    localQuadricToAmbient (algebraMap (Quadric ℚ) QuadricLocal a)
  rw [localQuadricToAmbient_algebraMap, localScale_algebraMap]
  exact congrArg (algebraMap Ambient AmbientLocal)
    (congrArg (fun φ : Quadric ℚ →ₐ[ℚ] Ambient => φ a) scale_quadricToAmbient)

open AlgebraicGeometry

noncomputable def localOverlap : (Spec (CommRingCat.of QuadricLocal)).Opens :=
  PrimeSpectrum.basicOpen (algebraMap (Quadric ℚ) QuadricLocal (quadricChartB ℚ)) ⊔
    PrimeSpectrum.basicOpen (algebraMap (Quadric ℚ) QuadricLocal (quadricChartA ℚ))

theorem localOverlap_isAffine : IsAffineOpen localOverlap := by
  let f := Spec.map (CommRingCat.ofHom (R := Quadric ℚ) (S := QuadricLocal)
    (algebraMap (Quadric ℚ) QuadricLocal))
  have h := (overlap_isAffine ℚ).preimage f
  let A : (Spec (CommRingCat.of (Quadric ℚ))).Opens := PrimeSpectrum.basicOpen (quadricChartA ℚ)
  let B : (Spec (CommRingCat.of (Quadric ℚ))).Opens := PrimeSpectrum.basicOpen (quadricChartB ℚ)
  change IsAffineOpen (f ⁻¹ᵁ (B ⊔ A)) at h
  rw [Scheme.Hom.preimage_sup] at h
  exact h

theorem preimage_localOverlap :
    Spec.map (CommRingCat.ofHom (R := QuadricLocal) (S := AmbientLocal) localQuadricToAmbient) ⁻¹ᵁ localOverlap =
      PrimeSpectrum.basicOpen (algebraMap Ambient AmbientLocal divisorEquation) := by
  let f := Spec.map (CommRingCat.ofHom (R := QuadricLocal) (S := AmbientLocal) localQuadricToAmbient)
  let A : (Spec (CommRingCat.of QuadricLocal)).Opens :=
    PrimeSpectrum.basicOpen (algebraMap (Quadric ℚ) QuadricLocal (quadricChartA ℚ))
  let B : (Spec (CommRingCat.of QuadricLocal)).Opens :=
    PrimeSpectrum.basicOpen (algebraMap (Quadric ℚ) QuadricLocal (quadricChartB ℚ))
  change f ⁻¹ᵁ (B ⊔ A) = _
  rw [Scheme.Hom.preimage_sup, sup_comm]
  change PrimeSpectrum.basicOpen (localQuadricToAmbient
      (algebraMap (Quadric ℚ) QuadricLocal (quadricChartA ℚ))) ⊔
    PrimeSpectrum.basicOpen (localQuadricToAmbient
      (algebraMap (Quadric ℚ) QuadricLocal (quadricChartB ℚ))) = _
  simp only [localQuadricToAmbient_algebraMap, quadricChartA_ambient, quadricChartB_ambient, map_mul]
  apply chart_products_basicOpen
    (algebraMap Ambient AmbientLocal (X 0))
    (algebraMap Ambient AmbientLocal (X 1))
    (algebraMap Ambient AmbientLocal (X 2))
    (algebraMap Ambient AmbientLocal (X 3))
  simp [divisorEquation]

theorem localOverlap_ne_basicOpen (g : QuadricLocal) :
    localOverlap ≠ PrimeSpectrum.basicOpen g := by
  intro hg
  have he := preimage_localOverlap
  rw [hg, SpecMap_preimage_basicOpen] at he
  change PrimeSpectrum.basicOpen (localQuadricToAmbient g) =
    PrimeSpectrum.basicOpen (algebraMap Ambient AmbientLocal divisorEquation) at he
  apply local_fixed_not_same_radical (localQuadricToAmbient g)
    (RingHom.congr_fun localScale_quadricToAmbient g)
  apply le_antisymm <;> apply Ideal.radical_le_radical_iff.mpr <;>
    rw [Ideal.span_singleton_le_iff_mem]
  · exact (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp he.ge
  · exact (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp he.le

theorem localOverlap_nonempty :
    (localOverlap : Set (Spec (CommRingCat.of QuadricLocal))).Nonempty := by
  by_contra h
  apply localOverlap_ne_basicOpen 0
  rw [PrimeSpectrum.basicOpen_zero]
  exact SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp h)

theorem localOverlap_not_principal :
    ¬ ∃ f : Γ(Spec (CommRingCat.of QuadricLocal), ⊤),
      (Spec (CommRingCat.of QuadricLocal)).basicOpen f = localOverlap := by
  rintro ⟨f, hf⟩
  rw [basicOpen_eq_of_affine'] at hf
  exact localOverlap_ne_basicOpen _ hf.symm

end MO271362
