import Mathlib

namespace MO271362

variable {R : Type*} [CommRing R]

def equation (a b c d : R) : R := a * d ^ 2 - b * c ^ 2

def chartA (x y z : R) : R := y ^ 2 - x * z

def chartB (y z w : R) : R := y * w - z ^ 2

theorem chartA_image (a b c d : R) :
    chartA (a * c) (a * d) (b * c) = a * equation a b c d := by
  unfold chartA equation
  ring

theorem chartB_image (a b c d : R) :
    chartB (a * d) (b * c) (b * d) = b * equation a b c d := by
  unfold chartB equation
  ring

theorem coordinates_agree (x y z w : R) (h : x * w = y * z) :
    x * chartB y z w = z * chartA x y z ∧
      y * chartB y z w = w * chartA x y z := by
  unfold chartA chartB
  constructor
  · linear_combination y * h
  · linear_combination z * h

/-- The two principal opens cover precisely the locus where their equations
generate the unit ideal. A Bézout relation reconstructs the normalized
coordinates without choosing a chart. -/
theorem inverse_of_bezout (x y z w p q : R) (h : x * w = y * z)
    (hu : chartA x y z * p + chartB y z w * q = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * p + z * q
    let d := y * p + w * q
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  dsimp only
  have ⟨hc, hd⟩ := coordinates_agree x y z w h
  have hx : chartA x y z * (x * p + z * q) = x := by
    linear_combination x * hu - q * hc
  have hy : chartA x y z * (y * p + w * q) = y := by
    linear_combination y * hu - q * hd
  have hz : chartB y z w * (x * p + z * q) = z := by
    linear_combination z * hu + p * hc
  have hw : chartB y z w * (y * p + w * q) = w := by
    linear_combination w * hu + p * hd
  refine ⟨by rw [hx, hy, hz, hw], ?_⟩
  have ha := chartA_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  have hb := chartB_image (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q)
  rw [hx, hy, hz] at ha
  rw [hy, hz, hw] at hb
  linear_combination -p * ha - q * hb -
    (equation (chartA x y z) (chartB y z w) (x * p + z * q) (y * p + w * q) - 1) * hu

theorem chartA_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartA x y z * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := x * t
    let d := y * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w t 0 h (by simpa using ht)

theorem chartB_inverse (x y z w t : R) (h : x * w = y * z)
    (ht : chartB y z w * t = 1) :
    let a := chartA x y z
    let b := chartB y z w
    let c := z * t
    let d := w * t
    (a * c, a * d, b * c, b * d) = (x, y, z, w) ∧ equation a b c d = 1 := by
  simpa using inverse_of_bezout x y z w 0 t h (by simpa using ht)

theorem recover_normalized (a b c d p q : R)
    (he : equation a b c d = 1) (hu : a * p + b * q = 1) :
    (chartA (a * c) (a * d) (b * c), chartB (a * d) (b * c) (b * d),
      a * c * p + b * c * q, a * d * p + b * d * q) = (a, b, c, d) := by
  have hc : a * c * p + b * c * q = c := by linear_combination c * hu
  have hd : a * d * p + b * d * q = d := by linear_combination d * hu
  rw [chartA_image, chartB_image, he, mul_one, mul_one, hc, hd]

section CoordinateRings

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev Coordinates := MvPolynomial (Fin 4) k

noncomputable def quadricIdeal : Ideal (Coordinates k) :=
  Ideal.span {X 0 * X 3 - X 1 * X 2}

noncomputable def normalizedIdeal : Ideal (Coordinates k) :=
  Ideal.span {equation (X 0) (X 1) (X 2) (X 3) - 1}

abbrev Quadric := Coordinates k ⧸ quadricIdeal k

abbrev Normalized := Coordinates k ⧸ normalizedIdeal k

noncomputable def normalizedCoordinate (i : Fin 4) : Normalized k :=
  Ideal.Quotient.mk _ (X i)

theorem normalized_equation :
    equation (normalizedCoordinate k 0) (normalizedCoordinate k 1)
      (normalizedCoordinate k 2) (normalizedCoordinate k 3) = 1 := by
  apply sub_eq_zero.mp
  unfold normalizedCoordinate
  change Ideal.Quotient.mk (normalizedIdeal k) (X 0) *
      Ideal.Quotient.mk (normalizedIdeal k) (X 3) ^ 2 -
      Ideal.Quotient.mk (normalizedIdeal k) (X 1) *
        Ideal.Quotient.mk (normalizedIdeal k) (X 2) ^ 2 - 1 = 0
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub, ← map_one
    (Ideal.Quotient.mk (normalizedIdeal k)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [equation]))

noncomputable def imageCoordinate : Fin 4 → Normalized k :=
  ![normalizedCoordinate k 0 * normalizedCoordinate k 2,
    normalizedCoordinate k 0 * normalizedCoordinate k 3,
    normalizedCoordinate k 1 * normalizedCoordinate k 2,
    normalizedCoordinate k 1 * normalizedCoordinate k 3]

noncomputable def quadricToNormalized : Quadric k →ₐ[k] Normalized k := by
  let eval : Coordinates k →ₐ[k] Normalized k := aeval (imageCoordinate k)
  refine Ideal.Quotient.liftₐ (quadricIdeal k) eval ?_
  have h : quadricIdeal k ≤ RingHom.ker (eval : Coordinates k →+* Normalized k) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (X 0 * X 3 - X 1 * X 2) = 0
    simp [eval, imageCoordinate]
    ring
  exact fun r hr => h hr

noncomputable def quadricCoordinate (i : Fin 4) : Quadric k :=
  Ideal.Quotient.mk _ (X i)

@[simp] theorem quadricToNormalized_coordinate (i : Fin 4) :
    quadricToNormalized k (quadricCoordinate k i) = imageCoordinate k i := by
  exact aeval_X (imageCoordinate k) i

theorem normalized_chart_cover :
    Ideal.span ({normalizedCoordinate k 0, normalizedCoordinate k 1} : Set (Normalized k)) =
      ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← normalized_equation k, equation]
  exact Ideal.sub_mem _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- A normalized tuple defines a map out of the hypersurface coordinate ring. -/
noncomputable def normalizedLift {S : Type*} [CommRing S] [Algebra k S]
    (v : Fin 4 → S) (hv : equation (v 0) (v 1) (v 2) (v 3) = 1) :
    Normalized k →ₐ[k] S := by
  let eval : Coordinates k →ₐ[k] S := aeval v
  refine Ideal.Quotient.liftₐ (normalizedIdeal k) eval ?_
  have h : normalizedIdeal k ≤ RingHom.ker (eval : Coordinates k →+* S) := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst r
    change eval (equation (X 0) (X 1) (X 2) (X 3) - 1) = 0
    simpa [eval, equation] using sub_eq_zero.mpr hv
  exact fun r hr => h hr

@[simp] theorem normalizedLift_coordinate {S : Type*} [CommRing S] [Algebra k S]
    (v : Fin 4 → S) (hv : equation (v 0) (v 1) (v 2) (v 3) = 1) (i : Fin 4) :
    normalizedLift k v hv (normalizedCoordinate k i) = v i :=
  aeval_X v i

theorem quadric_equation :
    quadricCoordinate k 0 * quadricCoordinate k 3 =
      quadricCoordinate k 1 * quadricCoordinate k 2 := by
  apply sub_eq_zero.mp
  unfold quadricCoordinate
  rw [← map_mul, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- A map from the quadric lifts through the normalized hypersurface whenever
the two chart elements generate the unit ideal in the target. -/
theorem exists_normalized_factor {S : Type*} [CommRing S] [Algebra k S]
    (φ : Quadric k →ₐ[k] S) (p q : S)
    (hu : chartA (φ (quadricCoordinate k 0)) (φ (quadricCoordinate k 1))
        (φ (quadricCoordinate k 2)) * p +
      chartB (φ (quadricCoordinate k 1)) (φ (quadricCoordinate k 2))
        (φ (quadricCoordinate k 3)) * q = 1) :
    ∃ ψ : Normalized k →ₐ[k] S, ψ.comp (quadricToNormalized k) = φ := by
  let x := φ (quadricCoordinate k 0)
  let y := φ (quadricCoordinate k 1)
  let z := φ (quadricCoordinate k 2)
  let w := φ (quadricCoordinate k 3)
  have he : x * w = y * z := by
    simpa [x, y, z, w] using congrArg φ (quadric_equation k)
  obtain ⟨hcoords, heq⟩ := inverse_of_bezout x y z w p q he hu
  let v : Fin 4 → S := ![chartA x y z, chartB y z w, x * p + z * q, y * p + w * q]
  have hv : equation (v 0) (v 1) (v 2) (v 3) = 1 := heq
  let ψ := normalizedLift k v hv
  refine ⟨ψ, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change ψ (quadricToNormalized k (quadricCoordinate k i)) = φ (quadricCoordinate k i)
  rw [quadricToNormalized_coordinate]
  simp only [Prod.mk.injEq] at hcoords
  fin_cases i <;>
    simp [ψ, imageCoordinate, v] <;>
    first | exact hcoords.1 | exact hcoords.2.1 | exact hcoords.2.2.1 | exact hcoords.2.2.2

theorem normalized_factor_unique {S : Type*} [CommRing S] [Algebra k S]
    (ψ χ : Normalized k →ₐ[k] S)
    (h : ψ.comp (quadricToNormalized k) = χ.comp (quadricToNormalized k)) :
    ψ = χ := by
  let a := normalizedCoordinate k 0
  let b := normalizedCoordinate k 1
  let c := normalizedCoordinate k 2
  let d := normalizedCoordinate k 3
  have he := normalized_equation k
  have himage (i : Fin 4) : ψ (imageCoordinate k i) = χ (imageCoordinate k i) := by
    simpa using congrArg (fun f : Quadric k →ₐ[k] S => f (quadricCoordinate k i)) h
  have hx : ψ a * ψ c = χ a * χ c := by simpa [imageCoordinate, a, c] using himage 0
  have hy : ψ a * ψ d = χ a * χ d := by simpa [imageCoordinate, a, d] using himage 1
  have hz : ψ b * ψ c = χ b * χ c := by simpa [imageCoordinate, b, c] using himage 2
  have hw : ψ b * ψ d = χ b * χ d := by simpa [imageCoordinate, b, d] using himage 3
  have ha₀ : chartA (a * c) (a * d) (b * c) = a := by
    rw [chartA_image, show equation a b c d = 1 from he, mul_one]
  have hb₀ : chartB (a * d) (b * c) (b * d) = b := by
    rw [chartB_image, show equation a b c d = 1 from he, mul_one]
  have ha : ψ a = χ a := by
    calc
      ψ a = ψ (chartA (a * c) (a * d) (b * c)) := congrArg ψ ha₀.symm
      _ = χ (chartA (a * c) (a * d) (b * c)) := by
        simp only [chartA, map_sub, map_pow, map_mul, hx, hy, hz]
      _ = χ a := congrArg χ ha₀
  have hb : ψ b = χ b := by
    calc
      ψ b = ψ (chartB (a * d) (b * c) (b * d)) := congrArg ψ hb₀.symm
      _ = χ (chartB (a * d) (b * c) (b * d)) := by
        simp only [chartB, map_sub, map_pow, map_mul, hy, hz, hw]
      _ = χ b := congrArg χ hb₀
  have hu : ψ a * (ψ d)^2 - ψ b * (ψ c)^2 = 1 := by
    simpa only [equation, map_sub, map_mul, map_pow, map_one] using
      congrArg ψ (show equation a b c d = 1 from he)
  rw [← ha] at hx hy
  rw [← hb] at hz hw
  have hc : ψ c = χ c := by
    linear_combination (ψ d)^2 * hx - (ψ c)^2 * hz - (ψ c - χ c) * hu
  have hd : ψ d = χ d := by
    linear_combination (ψ d)^2 * hy - (ψ c)^2 * hw - (ψ d - χ d) * hu
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change ψ (normalizedCoordinate k i) = χ (normalizedCoordinate k i)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

noncomputable def quadricChartA : Quadric k :=
  chartA (quadricCoordinate k 0) (quadricCoordinate k 1) (quadricCoordinate k 2)

noncomputable def quadricChartB : Quadric k :=
  chartB (quadricCoordinate k 1) (quadricCoordinate k 2) (quadricCoordinate k 3)

@[simp] theorem quadricToNormalized_chartA :
    quadricToNormalized k (quadricChartA k) = normalizedCoordinate k 0 := by
  simp [quadricChartA, chartA, imageCoordinate]
  exact (chartA_image _ _ _ _).trans (by rw [normalized_equation, mul_one])

@[simp] theorem quadricToNormalized_chartB :
    quadricToNormalized k (quadricChartB k) = normalizedCoordinate k 1 := by
  simp [quadricChartB, chartB, imageCoordinate]
  exact (chartB_image _ _ _ _).trans (by rw [normalized_equation, mul_one])

theorem factor_on_chartA :
    ∃ ψ : Normalized k →ₐ[k] Localization.Away (quadricChartA k),
      ψ.comp (quadricToNormalized k) = IsScalarTower.toAlgHom k (Quadric k) _ := by
  let S := Localization.Away (quadricChartA k)
  let φ : Quadric k →ₐ[k] S := IsScalarTower.toAlgHom k (Quadric k) S
  have hu : IsUnit (algebraMap (Quadric k) S (quadricChartA k)) :=
    IsLocalization.Away.algebraMap_isUnit (quadricChartA k)
  obtain ⟨p, hp⟩ := isUnit_iff_exists_inv.mp hu
  apply exists_normalized_factor k φ p 0
  have hφ : φ (quadricChartA k) * p = 1 := hp
  simpa [quadricChartA, chartA] using hφ

theorem factor_on_chartB :
    ∃ ψ : Normalized k →ₐ[k] Localization.Away (quadricChartB k),
      ψ.comp (quadricToNormalized k) = IsScalarTower.toAlgHom k (Quadric k) _ := by
  let S := Localization.Away (quadricChartB k)
  let φ : Quadric k →ₐ[k] S := IsScalarTower.toAlgHom k (Quadric k) S
  have hu : IsUnit (algebraMap (Quadric k) S (quadricChartB k)) :=
    IsLocalization.Away.algebraMap_isUnit (quadricChartB k)
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
  apply exists_normalized_factor k φ 0 q
  have hφ : φ (quadricChartB k) * q = 1 := hq
  simpa [quadricChartB, chartB] using hφ

/-- A factor map back to the quadric localization identifies the two
localizations, and the isomorphism extends the original quadric map. -/
theorem localized_equiv (r : Quadric k)
    (ψ : Normalized k →ₐ[k] Localization.Away r)
    (hψ : ψ.comp (quadricToNormalized k) =
      IsScalarTower.toAlgHom k (Quadric k) (Localization.Away r)) :
    ∃ e : Localization.Away r ≃+* Localization.Away (quadricToNormalized k r),
      e.toRingHom.comp (algebraMap (Quadric k) (Localization.Away r)) =
        (algebraMap (Normalized k) (Localization.Away (quadricToNormalized k r))).comp
          (quadricToNormalized k).toRingHom := by
  let S := Localization.Away r
  let T := Localization.Away (quadricToNormalized k r)
  let F : Quadric k →ₐ[k] T :=
    (IsScalarTower.toAlgHom k (Normalized k) T).comp (quadricToNormalized k)
  have hF : IsUnit (F r) :=
    IsLocalization.Away.algebraMap_isUnit (quadricToNormalized k r)
  let f : S →ₐ[k] T := IsLocalization.Away.liftAlgHom r hF
  have hψr : ψ (quadricToNormalized k r) = algebraMap (Quadric k) S r :=
    congrArg (fun m : Quadric k →ₐ[k] S => m r) hψ
  have hg : IsUnit (ψ (quadricToNormalized k r)) :=
    hψr ▸ IsLocalization.Away.algebraMap_isUnit r
  let g : T →ₐ[k] S := IsLocalization.Away.liftAlgHom (quadricToNormalized k r) hg
  have hf_apply (x : Quadric k) : f (algebraMap (Quadric k) S x) = F x := by
    exact IsLocalization.Away.lift_eq r hF x
  have hg_apply (x : Normalized k) : g (algebraMap (Normalized k) T x) = ψ x := by
    exact IsLocalization.Away.lift_eq (quadricToNormalized k r) hg x
  have hleft : g.toRingHom.comp f.toRingHom = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    apply RingHom.ext
    intro x
    change g (f (algebraMap (Quadric k) S x)) = algebraMap (Quadric k) S x
    rw [hf_apply]
    change g (algebraMap (Normalized k) T (quadricToNormalized k x)) = _
    rw [hg_apply]
    exact congrArg (fun m : Quadric k →ₐ[k] S => m x) hψ
  have hfactor : f.comp ψ = IsScalarTower.toAlgHom k (Normalized k) T := by
    apply normalized_factor_unique
    apply AlgHom.ext
    intro x
    change f (ψ (quadricToNormalized k x)) = F x
    rw [show ψ (quadricToNormalized k x) = algebraMap (Quadric k) S x from
      congrArg (fun m : Quadric k →ₐ[k] S => m x) hψ, hf_apply]
  have hright : f.toRingHom.comp g.toRingHom = RingHom.id T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (quadricToNormalized k r))
    apply RingHom.ext
    intro x
    change f (g (algebraMap (Normalized k) T x)) = algebraMap (Normalized k) T x
    rw [hg_apply]
    exact congrArg (fun m : Normalized k →ₐ[k] T => m x) hfactor
  refine ⟨RingEquiv.ofRingHom f.toRingHom g.toRingHom hright hleft, ?_⟩
  apply RingHom.ext
  intro x
  exact hf_apply x

open AlgebraicGeometry CategoryTheory in
theorem restriction_isIso (r : Quadric k)
    (ψ : Normalized k →ₐ[k] Localization.Away r)
    (hψ : ψ.comp (quadricToNormalized k) =
      IsScalarTower.toAlgHom k (Quadric k) (Localization.Away r)) :
    IsIso (Spec.map (CommRingCat.ofHom (quadricToNormalized k).toRingHom) ∣_
      (PrimeSpectrum.basicOpen r)) := by
  let f := (quadricToNormalized k).toRingHom
  obtain ⟨e, he⟩ := localized_equiv k r ψ hψ
  have he' : e.toRingHom = Localization.awayMap f r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    rw [he]
    apply RingHom.ext
    intro x
    simp [f, Localization.awayMap, IsLocalization.Away.map]
  let g : CommRingCat.of (Localization.Away r) ⟶ CommRingCat.of (Localization.Away (f r)) :=
    CommRingCat.ofHom (Localization.awayMap f r)
  have : IsIso g := by
    apply (ConcreteCategory.isIso_iff_bijective g).mpr
    change Function.Bijective (Localization.awayMap f r)
    rw [← he']
    exact e.bijective
  rw [Arrow.isIso_iff_isIso_of_isIso
    (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom f) r).hom]
  change IsIso (Spec.map g)
  infer_instance

open AlgebraicGeometry CategoryTheory in
private theorem affineOpen_of_restrict_isIso {X Y : Scheme} [IsAffine X]
    (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (hcharts : ∀ i, IsIso (f ∣_ U i)) (hcover : (⨆ i, f ⁻¹ᵁ U i) = ⊤) :
    IsAffineOpen (⨆ i, U i) := by
  have hsub : Set.range f ⊆ (⨆ i, U i : Y.Opens) := by
    rintro _ ⟨x, rfl⟩
    change x ∈ f ⁻¹ᵁ (⨆ i, U i)
    rw [f.preimage_iSup, hcover]
    trivial
  have hopen : IsOpenImmersion f := by
    apply IsZariskiLocalAtTarget.of_range_subset_iSup U hsub
    intro i
    have := hcharts i
    infer_instance
  have hrange : f.opensRange = ⨆ i, U i := by
    apply le_antisymm
    · exact hsub
    apply iSup_le
    intro i
    have hi := hcharts i
    rw [← Scheme.Opens.opensRange_ι (U i),
      ← Scheme.Hom.opensRange_comp_of_isIso (f ∣_ U i)]
    change Set.range (f ∣_ U i ≫ (U i).ι) ⊆ Set.range f
    rw [morphismRestrict_ι]
    rintro _ ⟨x, rfl⟩
    exact ⟨(f ⁻¹ᵁ U i).ι x, rfl⟩
  rw [← hrange]
  exact isAffineOpen_opensRange f

open AlgebraicGeometry CategoryTheory in
theorem overlap_isAffine :
    IsAffineOpen (PrimeSpectrum.basicOpen (quadricChartB k) ⊔
      PrimeSpectrum.basicOpen (quadricChartA k) :
      (Spec (CommRingCat.of (Quadric k))).Opens) := by
  let f := Spec.map (CommRingCat.ofHom (quadricToNormalized k).toRingHom)
  let r (i : Bool) : Quadric k := if i then quadricChartB k else quadricChartA k
  let U (i : Bool) : (Spec (CommRingCat.of (Quadric k))).Opens := PrimeSpectrum.basicOpen (r i)
  have hcharts (i : Bool) : IsIso (f ∣_ U i) := by
    cases i
    · obtain ⟨ψ, hψ⟩ := factor_on_chartA k
      exact restriction_isIso k _ ψ hψ
    · obtain ⟨ψ, hψ⟩ := factor_on_chartB k
      exact restriction_isIso k _ ψ hψ
  have hcover : (⨆ i, f ⁻¹ᵁ U i) = ⊤ := by
    simp only [U]
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
    convert normalized_chart_cover k using 1
    ext x
    simp [r]
  have ha := affineOpen_of_restrict_isIso f U hcharts hcover
  rw [iSup_bool_eq] at ha
  simpa [U, r] using ha

end CoordinateRings

end MO271362
