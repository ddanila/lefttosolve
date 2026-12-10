import Mathlib

open Filter

namespace A331625

private theorem dyadic_prime_count :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ C * (2 : ℝ) ^ j / (j + 1) := by
  let c : ℝ := (Real.log 4 + 1) * 2 / Real.log 2
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [c]
    positivity
  have hlim : Tendsto (fun j : ℕ => (2 : ℝ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have he := hlim.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp he
  refine ⟨max c (2 * (J + 1 : ℕ)), hc.trans_le (le_max_left _ _), ?_⟩
  intro j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hjJ : J ≤ j
  · have hh := hJ j hjJ
    have hfloor : ⌊(2 : ℝ) ^ (j + 1)⌋₊ = (2 : ℕ) ^ (j + 1) := by
      exact_mod_cast Nat.floor_natCast ((2 : ℕ) ^ (j + 1))
    rw [hfloor, Real.log_pow, pow_succ, Nat.cast_add, Nat.cast_one] at hh
    calc
      _ ≤ (Real.log 4 + 1) * (2 ^ j * 2) / ((j + 1) * Real.log 2) := hh
      _ = c * 2 ^ j / (j + 1) := by dsimp [c]; field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hp : (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast (Finset.card_le_card (show Nat.primesLE (2 ^ (j + 1)) ⊆
        Finset.Icc 1 (2 ^ (j + 1)) from fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩))
          |>.trans_eq (by simp : (Finset.Icc 1 (2 ^ (j + 1) : ℕ)).card = 2 ^ (j + 1))
    refine hp.trans ((le_div_iff₀ hj).mpr ?_)
    rw [pow_succ]
    have hjle : (j : ℝ) + 1 ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 ≤ J + 1 by omega)
    calc
      _ ≤ (2 * ((J + 1 : ℕ) : ℝ)) * 2 ^ j := by
        calc
          _ = (2 * ((j : ℝ) + 1)) * 2 ^ j := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Summing over the dyadic intervals gives a logarithmic bound in the
exponent of the prime cutoff. -/
theorem sum_inv_primes_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      (∑ p ∈ Nat.primesLE (2 ^ J), (p : ℝ)⁻¹) ≤ C * (1 + Real.log J) := by
  obtain ⟨C, hC, hc⟩ := dyadic_prime_count
  refine ⟨C, hC, ?_⟩
  have hs (J : ℕ) : (∑ p ∈ Nat.primesLE (2 ^ J), (p : ℝ)⁻¹) ≤ C * (harmonic J : ℝ) := by
    induction J with
    | zero => simp [harmonic, Nat.primesLE_eq_filter_Icc_two]
    | succ j ih =>
      let S := Nat.primesLE (2 ^ j)
      let T := Nat.primesLE (2 ^ (j + 1))
      have hST : S ⊆ T := Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
      have hbin : (∑ p ∈ T \ S, (p : ℝ)⁻¹) ≤ C / (j + 1) := by
        calc
          _ ≤ ∑ _p ∈ T \ S, ((2 : ℝ) ^ j)⁻¹ := by
            apply Finset.sum_le_sum
            intro p hp
            have hh := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
            have hpgt : (2 : ℕ) ^ j < p := by
              by_contra! h
              exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, hh.2⟩)
            exact inv_anti₀ (by positivity) (by exact_mod_cast hpgt.le)
          _ = ((T \ S).card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
          _ ≤ (T.card : ℝ) / (2 : ℝ) ^ j := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_le_card (show T \ S ⊆ T from Finset.sdiff_subset))
          _ ≤ _ := by
            rw [div_le_iff₀ (by positivity), show T.card = Nat.primeCounting (2 ^ (j + 1))
              from Nat.primesLE_card_eq_primeCounting _, div_mul_eq_mul_div]
            exact hc j
      change ∑ p ∈ T, (p : ℝ)⁻¹ ≤ _
      rw [← Finset.sum_sdiff hST (f := fun p : ℕ => (p : ℝ)⁻¹), harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      calc
        _ ≤ C / (j + 1) + C * (harmonic j : ℝ) := add_le_add hbin ih
        _ = _ := by push_cast; ring
  intro J
  exact (hs J).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) hC.le)

end A331625
