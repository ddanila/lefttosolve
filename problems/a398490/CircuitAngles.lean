import ChargeNorm
import CertifiedField

namespace A398490

open scoped Real

noncomputable def chordConjugate (θ : ℝ) : Bool := decide (π / 2 < θ)

/-- The product of complementary chord rotations has angle equal to the
sum of the complementary half-angles. -/
theorem complementary_product_phase {ι : Type*} (d : ℕ) (s : Finset ι)
    (a b M : ι → ℕ) (θ : ι → ℝ)
    (hM : ∀ j ∈ s, 0 < M j) (hθ : ∀ j ∈ s, 0 ≤ θ j) (hle : ∀ j ∈ s, θ j ≤ π)
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    let u := ∏ j ∈ s, (⟨a j, if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    quadraticEmbedding d u = (∏ j ∈ s, (M j : ℂ)) *
      Complex.exp ((↑(∑ j ∈ s, (π/2 - θ j)) : ℂ) * Complex.I) := by
  intro u
  let signedB (j : ι) : ℤ := if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)
  change quadraticEmbedding d (∏ j ∈ s, ⟨a j, signedB j⟩) = _
  rw [map_prod]
  have hf (j : ι) (hj : j ∈ s) :
      quadraticEmbedding d ⟨a j, signedB j⟩ =
        (M j : ℂ) * Complex.exp ((↑(π/2 - θ j) : ℂ) * Complex.I) := by
    have hm : (M j : ℝ) ≠ 0 := by exact_mod_cast (hM j hj).ne'
    have hs : (M j : ℝ)*Real.sin (θ j) = a j := by
      rw [mul_comm]
      exact (eq_div_iff hm).mp (hsin j hj)
    have hc : (M j : ℝ)*Real.cos (θ j) = (signedB j : ℝ)*Real.sqrt (d : ℝ) := by
      have h := primitive_chord_cos (hM j hj) (hθ j hj) (hle j hj) (hnorm j hj) (hsin j hj)
      by_cases ht : θ j ≤ π/2
      · simpa [signedB, chordConjugate, ht, not_lt_of_ge ht] using h
      · have ht' := lt_of_not_ge ht
        simpa [signedB, chordConjugate, ht, ht'] using h
    have hs' : (M j : ℂ) * (Real.sin (θ j) : ℂ) = a j := by exact_mod_cast hs
    have hc' : (M j : ℂ) * (Real.cos (θ j) : ℂ) =
      (signedB j : ℂ) * (Real.sqrt (d : ℝ) : ℂ) := by exact_mod_cast hc
    rw [quadraticEmbedding_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_add, ← mul_assoc (M j : ℂ) (Real.cos (θ j) : ℂ), hs', hc']
    simp
    ring
  rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← Finset.sum_mul, Complex.ofReal_sum]

/-- For an ordinary non-Gaussian block a real complementary product forces
a quadrant sum whose winding has the same parity as the chord count. The
Eisenstein case instead allows multiples of π/6. -/
theorem zero_charge_angles {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {x y den : ℤ} (hden : den ≠ 0) (u : Zsqrtd (-(d : ℤ))) (β θ : ℝ) (m : ℕ)
    (hβ : β = m * π/2 - θ)
    (hphase : quadraticEmbedding d u = (den : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
    (hcoords : 2*u.re = den*x ∧ 2*u.im = den*y)
    (hnorm : x^2+(d : ℤ)*y^2=4) :
    (∃ q : ℤ, θ = (q : ℝ)*π/2 ∧ q % 2 = (m : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, θ = (q : ℝ)*π/6) := by
  have hphase' := hphase
  rw [show u = ⟨u.re,u.im⟩ by cases u; rfl, quadraticEmbedding_apply, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hphase'
  have hre : (u.re : ℝ) = (den : ℝ)*Real.cos β := by
    have h := congrArg Complex.re hphase'
    simpa [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have him : (u.im : ℝ)*Real.sqrt (d : ℝ) = (den : ℝ)*Real.sin β := by
    have h := congrArg Complex.im hphase'
    simpa [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden
  rcases norm_four_non_gaussian hd hd1 hnorm with hy | ⟨h3, hx, _⟩
  · left
    have him0 : u.im = 0 := by
      have h := hcoords.2
      rw [hy, mul_zero] at h
      omega
    rw [him0, Int.cast_zero, zero_mul] at him
    have hsin : Real.sin β = 0 := (mul_eq_zero.mp him.symm).resolve_left hdenR
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨(m : ℤ)-2*k, ?_, by omega⟩
    push_cast
    linarith
  · right
    have hcos : 2 * Real.cos β = (x : ℝ) := by
      apply mul_left_cancel₀ hdenR
      have hc : 2*(u.re : ℝ) = (den : ℝ)*(x : ℝ) := by exact_mod_cast hcoords.1
      rw [hre] at hc
      linear_combination hc
    have hx' : x = 1 ∨ x = -1 := by
      rcases le_total 0 x with h | h
      · left; simpa [abs_of_nonneg h] using hx
      · right; rw [abs_of_nonpos h] at hx; omega
    have hcos' : Real.cos (3*β) = 1 ∨ Real.cos (3*β) = -1 := by
      rw [Real.cos_three_mul]
      rcases hx' with hx' | hx'
      · right
        rw [hx'] at hcos
        norm_num at hcos
        have hh : Real.cos β = 1/2 := by linarith
        norm_num [hh]
      · left
        rw [hx'] at hcos
        norm_num at hcos
        have hh : Real.cos β = -(1/2) := by linarith
        norm_num [hh]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (Real.sin_eq_zero_iff_cos_eq.mpr hcos')
    refine ⟨h3, 3*(m : ℤ)-2*k, ?_⟩
    push_cast
    linarith

/-- An actual finite collection of balanced chord rotations gives the
ordinary or Eisenstein angle quantization. -/
theorem balanced_chord_sum_angles {ι : Type*} {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (s : Finset ι) (a b M : ι → ℕ) (θ : ι → ℝ) (e : ι → Fin 4 → ℕ) (r : Fin 4 → ℤ)
    (hroot : ∀ i ≠ 0, (∃ j ∈ s, 0 < e j i) →
      cancellationPrime i ∣ (r i)^2 + d ∧ ¬ cancellationPrime i ∣ 2*r i)
    (hM : ∀ j ∈ s, 0 < M j) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (he : ∀ j ∈ s, e j 0 ≤ 1)
    (hfactor : ∀ j ∈ s, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i)
    (hθ : ∀ j ∈ s, 0 ≤ θ j) (hle : ∀ j ∈ s, θ j ≤ π)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ))
    (hC : ∀ i ≠ 0, ∑ j ∈ s, orientedChordCharge (denominatorPrime i) (r i)
      (a j) (b j) (M j) (chordConjugate (θ j)) = 0) :
    (∃ q : ℤ, (∑ j ∈ s, θ j) = (q : ℝ)*π/2 ∧ q % 2 = (s.card : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, (∑ j ∈ s, θ j) = (q : ℝ)*π/6) := by
  let u := ∏ j ∈ s, (⟨a j, if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)⟩ :
    Zsqrtd (-(d : ℤ)))
  let den := ∏ j ∈ s, (M j : ℤ)
  let β := ∑ j ∈ s, (π/2 - θ j)
  obtain ⟨x, y, _, _, hn, hre, him⟩ := norm_of_oriented_charges hd s a b M
    (fun j => chordConjugate (θ j)) e r hroot (fun j hj => (hM j hj).ne') hcop hnorm
    he hfactor (fun _ => 0) (fun i hi => (hC i hi).symm) rfl
  simp only [Int.natAbs_zero, pow_zero, Finset.prod_const_one, Nat.cast_one, mul_one] at hn hre him
  have hden : den ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => by exact_mod_cast (hM j hj).ne')
  have hβ : β = (s.card : ℝ)*π/2 - ∑ j ∈ s, θ j := by
    simp [β, Finset.sum_sub_distrib, nsmul_eq_mul]
    ring
  have hp : quadraticEmbedding d u = (den : ℂ) * Complex.exp ((β : ℂ)*Complex.I) := by
    simpa only [den, Int.cast_prod, Int.cast_natCast] using
      complementary_product_phase d s a b M θ hM hθ hle hnorm hsin
  exact zero_charge_angles hd hd1 hden u β _ s.card hβ hp ⟨hre, him⟩ (by norm_num at hn ⊢; exact hn)

/-- Positive quadrant winding and its parity impose the circuit length threshold. -/
theorem competing_length_of_quadrants {θ : ℝ} {m : ℕ} {q : ℤ} (hθ : 0 < θ)
    (hquad : θ = (q : ℝ)*π/2) (hpar : q % 2 = (m : ℤ) % 2)
    (hdense : 49*θ < (m : ℝ)) : (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m := by
  have hq : 0 < q := by
    have hqr := pos_of_mul_pos_left (show 0 < (q : ℝ)*π by linarith) Real.pi_pos.le
    exact_mod_cast hqr
  have angle_ge {n : ℤ} (h : n ≤ q) : (n : ℝ)*π/2 ≤ θ := by
    rw [hquad]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) Real.pi_pos.le) (by norm_num)
  by_cases hm : m % 2 = 1
  · left
    refine ⟨?_, hm⟩
    have hangle := angle_ge (show 1 ≤ q by omega)
    have hlen : (76 : ℝ) < (m : ℝ) := by linarith [Real.pi_gt_d2]
    exact Nat.succ_le_of_lt (by exact_mod_cast hlen)
  · right
    have hangle := angle_ge (show 2 ≤ q by omega)
    have hlen : (153 : ℝ) < (m : ℝ) := by linarith [Real.pi_gt_d2]
    exact Nat.succ_le_of_lt (by exact_mod_cast hlen)

/-- A positive sum quantized in multiples of π/6 exceeds the gain
available to any six-chord circuit. -/
theorem eisenstein_small_circuit_bound {θ : ℝ} {m : ℕ} (hθ : 0 < θ)
    (hquant : ∃ q : ℤ, θ = (q : ℝ)*π/6) (hm : m ≤ 6) : (m : ℝ) ≤ 49*θ := by
  obtain ⟨q, hq⟩ := hquant
  have hpos : 0 < q := by
    have hr := pos_of_mul_pos_left (show 0 < (q : ℝ)*π by linarith) Real.pi_pos.le
    exact_mod_cast hr
  have hle : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hbound := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
  have hm' : (m : ℝ) ≤ 6 := by exact_mod_cast hm
  linarith [Real.pi_gt_three]

end A398490
