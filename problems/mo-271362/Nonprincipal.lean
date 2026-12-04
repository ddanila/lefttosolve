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

end MO271362
