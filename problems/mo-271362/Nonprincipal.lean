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

theorem local_fixed_not_same_radical
    (hf : Prime (algebraMap Ambient AmbientLocal divisorEquation))
    (g : AmbientLocal) (hg : localScale g = g) :
    ¬ ((Ideal.span {algebraMap Ambient AmbientLocal divisorEquation}).radical =
      (Ideal.span {g}).radical) := by
  apply not_same_radical_of_scaling localScale localOrigin
    (algebraMap Ambient AmbientLocal divisorEquation) g
    (algebraMap Ambient AmbientLocal (C (2⁻¹ : ℚ))) hf localScale_divisorEquation hg
  · intro a
    exact RingHom.congr_fun localOrigin_localScale a
  · intro n hn
    rw [localOrigin_algebraMap, show origin (C (2⁻¹ : ℚ)) = (2⁻¹ : ℚ) by simp [origin]]
    exact ne_of_lt (pow_lt_one₀ (by norm_num) (by norm_num) hn)

end QuadricScaling

end MO271362
