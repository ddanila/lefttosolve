import DeterminantBounds

namespace A398490

def chargeVolume (v : Fin 4 → Fin 3 → ℤ) : ℤ := ∑ j, signedMinors v j

private theorem volume_difference (v : Fin 4 → Fin 3 → ℤ) :
    chargeVolume v = det3 (v 1-v 0) (v 2-v 0) (v 3-v 0) := by
  simp [chargeVolume, Fin.sum_univ_succ, signedMinors, det3]
  ring

private theorem even_det_of_even_row (a b c : Fin 3 → ℤ) (i : Fin 3)
    (ha : 2 ∣ a i) (hb : 2 ∣ b i) (hc : 2 ∣ c i) : 2 ∣ det3 a b c := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := hc
  fin_cases i
  · change a 0 = 2*x at hx
    change b 0 = 2*y at hy
    change c 0 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega
  · change a 1 = 2*x at hx
    change b 1 = 2*y at hy
    change c 1 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega
  · change a 2 = 2*x at hx
    change b 2 = 2*y at hy
    change c 2 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega

private theorem row_square_bound (v : Fin 4 → Fin 3 → ℤ) (i : Fin 3)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i) (hodd : ¬ 2 ∣ chargeVolume v) :
    ∑ j, (v j i)^2 ≤ 3*(chargeLimit i)^2 + (chargeLimit i-1)^2 := by
  have hsmall : ∃ j, |v j i| ≤ chargeLimit i-1 := by
    by_contra! h
    have he j : |v j i| = chargeLimit i := le_antisymm (hv j i) (by have := h j; omega)
    have hpar j : v j i % 2 = chargeLimit i % 2 := by
      have hj := he j
      by_cases hj' : 0 ≤ v j i
      · rw [abs_of_nonneg hj'] at hj
        rw [hj]
      · rw [abs_of_neg (lt_of_not_ge hj')] at hj
        omega
    have hdiff j : 2 ∣ v j i - v 0 i := by
      have h := hpar j
      have h₀ := hpar 0
      omega
    apply hodd
    rw [volume_difference]
    exact even_det_of_even_row _ _ _ i (hdiff 1) (hdiff 2) (hdiff 3)
  obtain ⟨j, hj⟩ := hsmall
  have hs : (v j i)^2 ≤ (chargeLimit i-1)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hrest : (∑ l ∈ (Finset.univ : Finset (Fin 4)).erase j, (v l i)^2) ≤ 3*(chargeLimit i)^2 := by
    calc
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 4)).erase j, (chargeLimit i)^2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv l i) 2
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => (v j i)^2) (Finset.mem_univ j)
  rw [← hsum]
  exact add_le_add hrest hs

private def rowSquare (x : Fin 4 → ℤ) : ℤ := ∑ j, (x j)^2

private def firstMinors (x : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![x 1-x 0, x 2-x 0, x 3-x 0, x 2-x 1, x 3-x 1, x 3-x 2]

private def complementaryMinors (y z : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![y 2*z 3-y 3*z 2, -(y 1*z 3-y 3*z 1), y 1*z 2-y 2*z 1,
    y 0*z 3-y 3*z 0, -(y 0*z 2-y 2*z 0), y 0*z 1-y 1*z 0]

private theorem chargeVolume_sq_le (v : Fin 4 → Fin 3 → ℤ) :
    (chargeVolume v)^2 ≤ 4 * rowSquare (fun j => v j 0) *
      rowSquare (fun j => v j 1) * rowSquare (fun j => v j 2) := by
  let x : Fin 4 → ℤ := fun j => v j 0
  let y : Fin 4 → ℤ := fun j => v j 1
  let z : Fin 4 → ℤ := fun j => v j 2
  let A := firstMinors x
  let B := complementaryMinors y z
  have hv : chargeVolume v = ∑ j, A j * B j := by
    simp [chargeVolume, Fin.sum_univ_succ, signedMinors, det3,
      A, B, x, y, z, firstMinors, complementaryMinors]
    ring
  have hA : ∑ j, (A j)^2 ≤ 4 * rowSquare x := by
    have he : ∑ j, (A j)^2 = 4 * rowSquare x - (∑ j, x j)^2 := by
      simp [A, firstMinors, rowSquare, Fin.sum_univ_succ]
      ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  have hB : ∑ j, (B j)^2 ≤ rowSquare y * rowSquare z := by
    have he : ∑ j, (B j)^2 = rowSquare y * rowSquare z - (∑ j, y j*z j)^2 := by
      simp [B, complementaryMinors, rowSquare, Fin.sum_univ_succ]
      ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  rw [hv]
  calc
    _ ≤ (∑ j, (A j)^2) * (∑ j, (B j)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
    _ ≤ (4 * rowSquare x) * (rowSquare y * rowSquare z) :=
      mul_le_mul hA hB (Finset.sum_nonneg (fun j _ => sq_nonneg (B j))) (by unfold rowSquare; positivity)
    _ = _ := by ring

/-- An odd signed minor sum is strictly smaller than the threshold for
an index-three circuit of odd length at least 77. -/
theorem odd_charge_volume_lt (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i) (hodd : ¬ 2 ∣ chargeVolume v) :
    |chargeVolume v| < 231 := by
  have h₀ : rowSquare (fun j => v j 0) ≤ 31 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 0 hv hodd
  have h₁ : rowSquare (fun j => v j 1) ≤ 31 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 1 hv hodd
  have h₂ : rowSquare (fun j => v j 2) ≤ 13 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 2 hv hodd
  have hbound : (chargeVolume v)^2 ≤ 4*31*31*13 := by
    refine (chargeVolume_sq_le v).trans ?_
    gcongr <;> unfold rowSquare <;> positivity
  rw [← sq_abs] at hbound
  by_contra! h
  have hs := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 231) h 2
  norm_num at hbound hs
  omega

/-- Every positive full-rank circuit that meets the odd or even length
threshold has index one or two. -/
theorem competing_circuit_small_index (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hsign : (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0))
    (hcompete : let m := ∑ j, primitiveCircuitWeight v j
      (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m) :
    circuitDivisor v = 1 ∨ circuitDivisor v = 2 := by
  let m := ∑ j, primitiveCircuitWeight v j
  change (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m at hcompete
  have hm : 77 ≤ m := by omega
  have hle := circuit_divisor_le_three v hv hm
  have hne : circuitDivisor v ≠ 0 := by
    intro h
    have hzero (j : Fin 4) : primitiveCircuitWeight v j = 0 := by
      simp [primitiveCircuitWeight, h]
    simp [m, hzero] at hm
  suffices hn3 : circuitDivisor v ≠ 3 by omega
  intro h3
  rcases hcompete with hodd | heven
  · have hmass : |chargeVolume v| = (circuitDivisor v : ℤ) * (m : ℤ) := by
      have hterm (j : Fin 4) : |signedMinors v j| =
          (circuitDivisor v : ℤ) * (primitiveCircuitWeight v j : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.div_mul_cancel (circuitDivisor_dvd v j)).symm.trans (Nat.mul_comm _ _)
      have habs : |chargeVolume v| = ∑ j, |signedMinors v j| := by
        rcases hsign with h | h
        · rw [chargeVolume, abs_of_nonneg (Finset.sum_nonneg (fun j _ => h j))]
          exact Finset.sum_congr rfl (fun j _ => (abs_of_nonneg (h j)).symm)
        · rw [chargeVolume, abs_of_nonpos (Finset.sum_nonpos (fun j _ => h j)),
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun j _ => (abs_of_nonpos (h j)).symm)
      rw [habs]
      simp only [hterm, ← Finset.mul_sum, m, Nat.cast_sum]
    rw [h3] at hmass
    have hParity : ¬ 2 ∣ chargeVolume v := by
      intro he
      have he' : (2 : ℤ) ∣ |chargeVolume v| := by
        by_cases h : 0 ≤ chargeVolume v
        · simpa only [abs_of_nonneg h] using he
        · simpa only [abs_of_neg (lt_of_not_ge h), dvd_neg] using he
      omega
    have hshort := odd_charge_volume_lt v hv hParity
    omega
  · have h := circuit_scaled_length_le v hv
    change circuitDivisor v * m ≤ 288 at h
    rw [h3] at h
    omega

end A398490
