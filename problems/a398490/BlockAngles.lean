import ChordPhases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

namespace A398490

open scoped Real

private noncomputable def algebraicRadical (d : ℕ) : algebraicClosure ℚ ℂ :=
  ⟨chordRadical d, mem_algebraicClosure_iff'.mpr <|
    IsIntegral.of_pow (R := ℚ) (by decide : 0 < 2) (by
      rw [chordRadical_sq]
      simpa only [map_neg, map_natCast] using isIntegral_algebraMap (A := ℂ) (x := -(d : ℚ)))⟩

/-- If the total doubled phase is one, each non-Gaussian block of a
distinct squarefree class has a half-angle sum in multiples of π/2. -/
theorem block_angles_of_phase_product {ι : Type*} (d : ι → ℕ) (θ : ι → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hinj : Function.Injective d)
    (a b : ι → ℚ)
    (hpos : ∀ j, Complex.exp (2 * (θ j : ℂ) * Complex.I) =
      (a j : ℂ) + (b j : ℂ) * chordRadical (d j))
    (hneg : ∀ j, Complex.exp (-(2 * (θ j : ℂ) * Complex.I)) =
      (a j : ℂ) - (b j : ℂ) * chordRadical (d j))
    (s : Finset ι) (t : ι) (ht : t ∈ s) (htd : d t ≠ 1)
    (hsum : ∑ j ∈ s, θ j = π) :
    ∃ m : ℤ, θ t = (m : ℝ) * π / 2 := by
  let K := algebraicClosure ℚ ℂ
  let : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsGalois ℚ K := IsAlgClosure.isGalois ℚ (algebraicClosure ℚ ℂ)
  let E := K.val.toRingHom
  have hcomm (q : ℚ) : E (algebraMap ℚ K q) = (q : ℂ) := rfl
  let δ : ι → K := fun j => algebraicRadical (d j)
  let w : ι → K := fun j => algebraMap ℚ K (a j) + algebraMap ℚ K (b j) * δ j
  have hδ (j : ι) : E (δ j) = chordRadical (d j) := rfl
  have hw (j : ι) : E (w j) = Complex.exp (2 * (θ j : ℂ) * Complex.I) := by
    simpa only [w, map_add, map_mul, hcomm, hδ] using (hpos j).symm
  have hw0 (j : ι) : w j ≠ 0 := by
    intro h
    exact Complex.exp_ne_zero _ ((hw j).symm.trans (by rw [h, map_zero]))
  let z : ι → Kˣ := fun j => Units.mk0 (w j) (hw0 j)
  have hs : ∀ j, (δ j)^2 = -(d j : K) := by
    intro j
    apply E.injective
    rw [map_pow, hδ, chordRadical_sq, map_neg, map_natCast]
  have hzi (j : ι) : ((z j)⁻¹ : Kˣ).val =
      algebraMap ℚ K (a j) - algebraMap ℚ K (b j) * δ j := by
    change (w j)⁻¹ = _
    apply E.injective
    rw [map_inv₀, hw, ← Complex.exp_neg, hneg, map_sub, map_mul, hcomm, hcomm, hδ]
  have hp : ∏ j ∈ s, z j = 1 := by
    apply Units.ext
    apply E.injective
    simp only [Units.coe_prod, Units.val_one, map_prod, map_one]
    change ∏ j ∈ s, E (w j) = 1
    simp_rw [hw]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum]
    have he : (2 : ℂ) * (π : ℂ) * Complex.I = (1 : ℤ) * (2 * (π : ℂ) * Complex.I) := by simp
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨n, hn⟩ := quadratic_phase_two_power δ (fun j => -(d j : ℚ)) a b z
    (fun j => by simpa only [map_neg, map_natCast] using hs j)
    (fun _ => rfl) hzi t
    (fun j hj => squarefree_radical_product_not_rational (hd t) (hd j)
      (fun he => hj (hinj he).symm) (hs t) (hs j)) s ht hp
  have hpow : (w t) ^ (2 ^ n : ℕ) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, z, Units.val_mk0] using congrArg Units.val hn
  have htrace : ∃ q : ℚ, w t + (w t)⁻¹ = algebraMap ℚ K q := by
    refine ⟨a t + a t, ?_⟩
    have hi := hzi t
    change (w t)⁻¹ = _ at hi
    rw [hi, map_add]
    dsimp [w]
    ring
  have htwo := phase_square_of_non_gaussian (hd t) htd (hs t) (a t) (b t)
    (by rfl) (hzi t) (phase_fourth_of_rational_trace hpow htrace)
  apply angle_of_phase_square
  rw [← hw, ← map_pow, htwo, map_one]

/-- The non-Gaussian constraints and the total angle also force
the Gaussian block, when present, to be a multiple of π/2. -/
theorem all_block_angles {ι : Type*} (d : ι → ℕ) (θ : ι → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hinj : Function.Injective d)
    (a b : ι → ℚ)
    (hpos : ∀ j, Complex.exp (2 * (θ j : ℂ) * Complex.I) =
      (a j : ℂ) + (b j : ℂ) * chordRadical (d j))
    (hneg : ∀ j, Complex.exp (-(2 * (θ j : ℂ) * Complex.I)) =
      (a j : ℂ) - (b j : ℂ) * chordRadical (d j))
    (s : Finset ι) (hsum : ∑ j ∈ s, θ j = π) (t : ι) (ht : t ∈ s) :
    ∃ m : ℤ, θ t = (m : ℝ) * π / 2 := by
  classical
  have hnon j (hj : j ∈ s) (hjd : d j ≠ 1) :=
    block_angles_of_phase_product d θ hd hinj a b hpos hneg s j hj hjd hsum
  by_cases h : d t = 1
  · have hrest : ∀ j ∈ s.erase t, ∃ m : ℤ, θ j = (m : ℝ) * π / 2 := by
      intro j hj
      obtain ⟨hjt, hjs⟩ := Finset.mem_erase.mp hj
      exact hnon j hjs (fun he => hjt (hinj (he.trans h.symm)))
    choose m hm using hrest
    let f : ι → ℤ := fun j => if hj : j ∈ s.erase t then m j hj else 0
    have hsum' : ∑ j ∈ s.erase t, θ j = ((∑ j ∈ s.erase t, f j : ℤ) : ℝ) * π / 2 := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by simpa only [f, dif_pos hj] using hm j hj
    have ht' := Finset.sum_erase_add s θ ht
    rw [hsum', hsum] at ht'
    refine ⟨2 - ∑ j ∈ s.erase t, f j, ?_⟩
    push_cast only [Int.cast_sub, Int.cast_ofNat]
    linarith
  · exact hnon t ht h

end A398490
