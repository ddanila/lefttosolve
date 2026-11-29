import SeparatePhases
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Galois.Infinite

namespace A398490

private theorem radical_sign {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) {x : K} {d : F} (hx : x^2 = algebraMap F K d) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hx, σ.commutes]

/-- If the product of two quadratic radicals is outside the base field,
some automorphism acts on them with opposite signs. -/
theorem radical_opposite_signs {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] {x y : K} {d e : F}
    (hx : x^2 = algebraMap F K d) (hy : y^2 = algebraMap F K e)
    (hxy : x * y ∉ (⊥ : IntermediateField F K)) :
    ∃ σ : K ≃ₐ[F] K, (σ x = x ∧ σ y = -y) ∨ (σ x = -x ∧ σ y = y) := by
  rw [InfiniteGalois.mem_bot_iff_fixed] at hxy
  push Not at hxy
  obtain ⟨σ, hσ⟩ := hxy
  refine ⟨σ, ?_⟩
  rcases radical_sign σ hx with hx' | hx' <;> rcases radical_sign σ hy with hy' | hy'
  · exfalso
    exact hσ (by rw [map_mul, hx', hy'])
  · exact Or.inl ⟨hx', hy'⟩
  · exact Or.inr ⟨hx', hy'⟩
  · exfalso
    exact hσ (by rw [map_mul, hx', hy', neg_mul_neg])

private theorem squarefree_dvd_of_product_square {d e : ℕ} (hd : Squarefree d)
    (h : IsSquare (d * e)) : d ∣ e := by
  obtain ⟨m, hm⟩ := h
  have hdvd : d ∣ m := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [pow_two, ← hm]; exact dvd_mul_right d e)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c^2, Nat.mul_left_cancel (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  rw [hm, hc]
  ring

/-- Distinct squarefree classes give radicals whose product is outside ℚ. -/
theorem squarefree_radical_product_not_rational {K : Type*} [Field K] [Algebra ℚ K]
    {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e)
    {x y : K} (hx : x^2 = -(d : K)) (hy : y^2 = -(e : K)) :
    x * y ∉ (⊥ : IntermediateField ℚ K) := by
  intro h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
  have hrat : (d * e : ℚ) = q * q := by
    apply (algebraMap ℚ K).injective
    rw [map_mul, map_mul, hq, ← pow_two, mul_pow, hx, hy, neg_mul_neg]
    simp only [map_natCast]
  have hs : IsSquare (d * e) := Rat.isSquare_natCast_iff.mp
    ⟨q, by simpa only [Nat.cast_mul] using hrat⟩
  apply hne
  exact Nat.dvd_antisymm (squarefree_dvd_of_product_square hd hs)
    (squarefree_dvd_of_product_square he (by simpa only [Nat.mul_comm e d] using hs))

/-- A product relation among norm-one quadratic phases forces each phase to
have two-power order if the corresponding radical products are outside the base field. -/
theorem quadratic_phase_two_power {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (δ : ι → K) (d a b : ι → F) (z : ι → Kˣ)
    (hd : ∀ j, (δ j)^2 = algebraMap F K (d j))
    (hz : ∀ j, (z j : K) = algebraMap F K (a j) + algebraMap F K (b j) * δ j)
    (hinv : ∀ j, ((z j)⁻¹ : Kˣ).val =
      algebraMap F K (a j) - algebraMap F K (b j) * δ j)
    (t : ι) (hpair : ∀ j ≠ t, δ t * δ j ∉ (⊥ : IntermediateField F K))
    (s : Finset ι) (ht : t ∈ s) (hprod : ∏ j ∈ s, z j = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  apply phase_two_power_of_opposite_signs z t _ s ht hprod
  intro j hj
  obtain ⟨σ, hσ⟩ := radical_opposite_signs (hd t) (hd j) (hpair j hj)
  let f : Kˣ →* Kˣ := Units.map σ.toMonoidHom
  have fixed (l : ι) (h : σ (δ l) = δ l) : f (z l) = z l := by
    apply Units.ext
    change σ (z l : K) = (z l : K)
    rw [hz, map_add, map_mul, σ.commutes, σ.commutes, h]
  have inverted (l : ι) (h : σ (δ l) = -δ l) : f (z l) = (z l)⁻¹ := by
    apply Units.ext
    change σ (z l : K) = ((z l)⁻¹ : Kˣ).val
    rw [hz, hinv, map_add, map_mul, σ.commutes, σ.commutes, h, mul_neg, sub_eq_add_neg]
  refine ⟨f, ?_, fun l => (radical_sign σ (hd l)).imp (fixed l) (inverted l)⟩
  rcases hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨fixed t h₁, inverted j h₂⟩
  · exact Or.inr ⟨inverted t h₁, fixed j h₂⟩

end A398490
