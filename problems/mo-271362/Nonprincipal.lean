import Mathlib

namespace MO271362

/-- A fixed element cannot define the same vanishing locus as a prime
whose scaling factor has infinite multiplicative order at a fixed point. -/
theorem not_same_radical_of_scaling {R K : Type*}
    [CommRing R] [IsDomain R] [Field K]
    (σ : R →+* R) (atOrigin : R →+* K) (f g c : R)
    (hf : Prime f) (hσf : σ f = c * f) (hσg : σ g = g)
    (hOrigin : ∀ a, atOrigin (σ a) = atOrigin a)
    (hc : ∀ n : ℕ, n ≠ 0 → atOrigin c ^ n ≠ 1) :
    ¬ ((Ideal.span {f}).radical = (Ideal.span {g}).radical) := by
  intro h
  have hdf : ∃ n : ℕ, g ∣ f ^ n := by
    have hm : f ∈ (Ideal.span {g}).radical :=
      h ▸ Ideal.le_radical (Ideal.subset_span (by simp))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hm
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  have hdg : f ∣ g := by
    have hm : g ∈ (Ideal.span {f}).radical :=
      h.symm ▸ Ideal.le_radical (Ideal.subset_span (by simp))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hm
    exact hf.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hn)
  obtain ⟨n, hn⟩ := hdf
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow hf n).mp hn
  obtain ⟨u, hu⟩ := hm.symm
  have hm0 : m ≠ 0 := by
    intro hm0
    subst m
    have hunit : IsUnit g := (associated_one_iff_isUnit.mp (by simpa using hm))
    exact hf.not_isUnit (isUnit_of_dvd_unit hdg hunit)
  have he : f ^ m * (c ^ m * σ (u : R)) = f ^ m * (u : R) := by
    have hmapped := congrArg σ hu
    rw [map_mul, map_pow, hσf, hσg, ← hu, mul_pow] at hmapped
    linear_combination hmapped
  have he' := mul_left_cancel₀ (pow_ne_zero m hf.ne_zero) he
  have hk := congrArg atOrigin he'
  rw [map_mul, map_pow, hOrigin] at hk
  have hu0 : atOrigin (u : R) ≠ 0 := (u.isUnit.map atOrigin).ne_zero
  apply hc m hm0
  exact mul_right_cancel₀ hu0 (by simpa only [one_mul] using hk)

section QuadricScaling

open MvPolynomial

abbrev Ambient := MvPolynomial (Fin 4) ℚ

noncomputable def scale : Ambient →ₐ[ℚ] Ambient :=
  aeval ![C 2 * X 0, C 2 * X 1, C (2⁻¹ : ℚ) * X 2, C (2⁻¹ : ℚ) * X 3]

noncomputable def origin : Ambient →ₐ[ℚ] ℚ := aeval (fun _ => 0)

noncomputable def divisorEquation : Ambient :=
  X 0 * X 3 ^ 2 - X 1 * X 2 ^ 2

theorem origin_scale : origin.comp scale = origin := by
  apply algHom_ext
  intro i
  fin_cases i <;> simp [origin, scale]

theorem scale_divisorEquation :
    scale divisorEquation = C (2⁻¹ : ℚ) * divisorEquation := by
  have h : (C 2 : Ambient) * C (2⁻¹ : ℚ) ^ 2 = C (2⁻¹ : ℚ) := by
    rw [← map_pow, ← map_mul]
    norm_num
  simp [scale, divisorEquation]
  linear_combination ((X 0 : Ambient) * X 3 ^ 2 - X 1 * X 2 ^ 2) * h

theorem scale_quadric_coordinates (i : Fin 4) (j : Fin 4)
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    scale (X i * X j) = X i * X j := by
  have h : (C 2 : Ambient) * C (2⁻¹ : ℚ) = 1 := by
    rw [← map_mul, ← map_one C]
    norm_num
  have hi' : scale (X i) = C 2 * X i := by
    rcases hi with rfl | rfl <;> simp [scale]
  have hj' : scale (X j) = C (2⁻¹ : ℚ) * X j := by
    rcases hj with rfl | rfl <;> simp [scale]
  rw [map_mul, hi', hj']
  calc
    _ = (C 2 * C (2⁻¹ : ℚ)) * (X i * X j) := by ring
    _ = _ := by rw [h, one_mul]

noncomputable def originIdeal : Ideal Ambient := RingHom.ker origin.toRingHom

instance originIdeal_isPrime : originIdeal.IsPrime := RingHom.ker_isPrime _

abbrev AmbientLocal := Localization.AtPrime originIdeal

noncomputable def localOrigin : AmbientLocal →+* ℚ :=
  IsLocalization.lift (M := originIdeal.primeCompl)
    (g := origin.toRingHom) fun s => isUnit_iff_ne_zero.mpr s.property

@[simp] theorem localOrigin_algebraMap (a : Ambient) :
    localOrigin (algebraMap Ambient AmbientLocal a) = origin a :=
  IsLocalization.lift_eq _ a

noncomputable def localScale : AmbientLocal →+* AmbientLocal :=
  IsLocalization.lift (M := originIdeal.primeCompl)
    (g := (algebraMap Ambient AmbientLocal).comp scale.toRingHom) fun s => by
      have hs : scale s.val ∈ originIdeal.primeCompl := by
        change origin (scale s.val) ≠ 0
        rw [show origin (scale s.val) = origin s.val from congrArg
          (fun φ : Ambient →ₐ[ℚ] ℚ => φ s.val) origin_scale]
        exact s.property
      exact IsLocalization.map_units AmbientLocal ⟨scale s.val, hs⟩

@[simp] theorem localScale_algebraMap (a : Ambient) :
    localScale (algebraMap Ambient AmbientLocal a) =
      algebraMap Ambient AmbientLocal (scale a) :=
  IsLocalization.lift_eq _ a

theorem localOrigin_localScale : localOrigin.comp localScale = localOrigin := by
  apply IsLocalization.ringHom_ext originIdeal.primeCompl
  apply RingHom.ext
  intro a
  change localOrigin (localScale (algebraMap Ambient AmbientLocal a)) =
    localOrigin (algebraMap Ambient AmbientLocal a)
  rw [localScale_algebraMap, localOrigin_algebraMap, localOrigin_algebraMap]
  exact congrArg (fun φ : Ambient →ₐ[ℚ] ℚ => φ a) origin_scale

theorem localScale_divisorEquation :
    localScale (algebraMap Ambient AmbientLocal divisorEquation) =
      algebraMap Ambient AmbientLocal (C (2⁻¹ : ℚ)) *
        algebraMap Ambient AmbientLocal divisorEquation := by
  rw [localScale_algebraMap, scale_divisorEquation, map_mul]

theorem divisorEquation_prime : Prime divisorEquation := by
  let R := MvPolynomial (Fin 3) ℚ
  have hX0 : Irreducible (X 0 : R) := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv ℚ 2)).mp
    rw [finSuccEquiv_X_zero]
    exact Polynomial.irreducible_X
  have hX2 : Irreducible (X 2 : R) := by
    apply (MulEquiv.irreducible_iff (renameEquiv ℚ (Equiv.swap (2 : Fin 3) 0))).mp
    simpa using hX0
  have hrel : IsRelPrime (X 2 : R) (-(X 0 * X 1 ^ 2)) := by
    apply hX2.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    let eval : R →ₐ[ℚ] ℚ := aeval ![1, 1, 0]
    have h := congrArg eval hq
    have h0 : eval (X 0) = 1 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 0
    have h1 : eval (X 1) = 1 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 1
    have h2 : eval (X 2) = 0 := aeval_X (![1, 1, 0] : Fin 3 → ℚ) 2
    rw [map_neg, map_mul, map_pow, h0, h1, map_mul, h2] at h
    norm_num at h
  have hp : Irreducible (Polynomial.C ((X 2 : R) ^ 2) * Polynomial.X +
      Polynomial.C (-(X 0 * X 1 ^ 2))) :=
    Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ (X_ne_zero 2)) hrel.pow_left
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℚ 3)).mp
  change Irreducible (finSuccEquiv ℚ 3
    (X 0 * X (2 : Fin 3).succ ^ 2 - X (0 : Fin 3).succ * X (1 : Fin 3).succ ^ 2))
  simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  simpa only [map_neg, map_mul, map_pow, sub_eq_add_neg, mul_comm Polynomial.X] using hp

theorem local_divisorEquation_prime :
    Prime (algebraMap Ambient AmbientLocal divisorEquation) := by
  have hD : (Ideal.span {divisorEquation}).IsPrime :=
    (Ideal.span_singleton_prime divisorEquation_prime.ne_zero).mpr divisorEquation_prime
  have hle : Ideal.span {divisorEquation} ≤ originIdeal := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_singleton_iff] at ha
    subst a
    change origin divisorEquation = 0
    simp [origin, divisorEquation]
  have hdis : Disjoint (originIdeal.primeCompl : Set Ambient)
      (Ideal.span {divisorEquation} : Set Ambient) :=
    Set.disjoint_left.mpr fun _ ha hb => ha (hle hb)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint originIdeal.primeCompl
    AmbientLocal (Ideal.span {divisorEquation}) hD hdis
  rw [Ideal.map_span, Set.image_singleton] at hp
  apply (Ideal.span_singleton_prime ?_).mp hp
  intro hz
  apply divisorEquation_prime.ne_zero
  apply IsLocalization.injective AmbientLocal originIdeal.primeCompl_le_nonZeroDivisors
  simpa using hz

theorem local_fixed_not_same_radical
    (g : AmbientLocal) (hg : localScale g = g) :
    ¬ ((Ideal.span {algebraMap Ambient AmbientLocal divisorEquation}).radical =
      (Ideal.span {g}).radical) := by
  apply not_same_radical_of_scaling localScale localOrigin
    (algebraMap Ambient AmbientLocal divisorEquation) g
    (algebraMap Ambient AmbientLocal (C (2⁻¹ : ℚ))) local_divisorEquation_prime localScale_divisorEquation hg
  · intro a
    exact RingHom.congr_fun localOrigin_localScale a
  · intro n hn
    rw [localOrigin_algebraMap, show origin (C (2⁻¹ : ℚ)) = (2⁻¹ : ℚ) by simp [origin]]
    exact ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) hn)

end QuadricScaling

end MO271362
