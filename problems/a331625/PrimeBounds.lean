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

/-- A quadratic upper bound for the indexed primes with a fixed shift.
Only Chebyshev's lower bound on the number of primes is used. -/
theorem nth_prime_le_shifted_square :
    ∃ D : ℕ, ∀ r : ℕ, Nat.nth Nat.Prime r ≤ (r + D + 1) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (show 0 < Real.log 2 / 8 by positivity)
  have hn := tendsto_natCast_atTop_atTop.eventually he
  obtain ⟨D, hD⟩ := eventually_atTop.mp hn
  refine ⟨D + 2, fun r => ?_⟩
  let n : ℕ := r + (D + 2) + 1
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hDn : D ≤ n := by dsimp [n]; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpos : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hl := hD n hDn
  change ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 8) * ‖(n : ℝ) ^ (1 : ℝ)‖ at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hlogn,
    abs_of_nonneg hpos.le] at hl
  have hlogsq : Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log 2 + 2 * Real.log n := by
    have hu : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    apply (Real.log_le_log (by positivity) hu).trans_eq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hbase : 0 < Real.log ((n : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hineq : (n : ℝ) ≤ (Nat.primeCounting (n ^ 2) : ℝ) := by
    have hcheb := Chebyshev.pi_ge (n ^ 2)
    push_cast at hcheb
    apply le_trans ((le_div_iff₀ hbase).mpr ?_) hcheb
    rw [Real.log_pow]
    have htwice : (n : ℝ) * (2 * Real.log n) ≤ (n : ℝ) * (2 * (Real.log 2 / 8 * n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) hpos.le
    have hpoly : 0 ≤ (n : ℝ) ^ 2 * Real.log 2 - (n : ℝ) * Real.log 2 - Real.log 2 := by
      have hquad : 0 ≤ (n : ℝ) ^ 2 - n - 1 := by nlinarith
      nlinarith only [mul_nonneg hquad hlog2.le]
    push_cast
    nlinarith only [hlogsq, hl, htwice, hpoly, hlog2]
  have hcount : n ≤ Nat.primeCounting (n ^ 2) := by exact_mod_cast hineq
  change Nat.nth Nat.Prime r ≤ n ^ 2
  by_contra! h
  have hc := Nat.monotone_primeCounting' (show n ^ 2 + 1 ≤ Nat.nth Nat.Prime r by omega)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at hc
  have hrn : r < n := by dsimp [n]; omega
  omega

/-- The prime indexed by a logarithmic rank, raised to any fixed exponent,
is smaller than K for all sufficiently large K. -/
theorem eventually_prime_separation {C : ℝ} (hC : 0 < C) (q : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ r : ℕ, (r : ℝ) ≤ C * (1 + Real.log K) →
      Nat.nth Nat.Prime r ^ q < K := by
  obtain ⟨D, hD⟩ := nth_prime_le_shifted_square
  let δ : ℝ := 1 / (4 * ((q : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he := (isLittleO_log_rpow_atTop hδ).bound
    (show (0 : ℝ) < 1 / (2 * C) by positivity)
  have he' := tendsto_natCast_atTop_atTop.eventually he
  have hpowlim := (tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hconst := hpowlim.eventually (eventually_ge_atTop (2 * (C + (D : ℝ) + 1)))
  filter_upwards [he', hconst, eventually_gt_atTop (1 : ℕ)] with K hl hc hK r hr
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hexp : 0 ≤ (K : ℝ) ^ δ := Real.rpow_nonneg hKpos.le _
  have hx : Real.log (K : ℝ) ≤ (1 / (2 * C)) * ((K : ℝ) ^ δ) := by
    change ‖Real.log (K : ℝ)‖ ≤ (1 / (2 * C)) * ‖(K : ℝ) ^ δ‖ at hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hK'.le),
      abs_of_nonneg hexp] using hl
  have hcx : C * Real.log (K : ℝ) ≤ ((K : ℝ) ^ δ) / 2 := by
    calc
      _ ≤ C * ((1 / (2 * C)) * ((K : ℝ) ^ δ)) := mul_le_mul_of_nonneg_left hx hC.le
      _ = _ := by field_simp
  have hr' : (r : ℝ) + D + 1 ≤ (K : ℝ) ^ δ := by
    change 2 * (C + (D : ℝ) + 1) ≤ (K : ℝ) ^ δ at hc
    nlinarith only [hr, hc, hcx]
  have hp : (Nat.nth Nat.Prime r : ℝ) ≤ ((r : ℝ) + D + 1) ^ 2 := by exact_mod_cast hD r
  have hδq : δ * (2 * (q : ℝ)) < 1 := by
    dsimp [δ]
    have hden : 0 < 4 * ((q : ℝ) + 1) := by positivity
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_one hden).mpr (by linarith : 2 * (q : ℝ) < 4 * ((q : ℝ) + 1))
  exact_mod_cast (show (Nat.nth Nat.Prime r : ℝ) ^ q < (K : ℝ) from by
    calc
      _ ≤ (((K : ℝ) ^ δ) ^ 2) ^ q :=
        pow_le_pow_left₀ (by positivity) (hp.trans (pow_le_pow_left₀ (by positivity) hr' 2)) q
      _ = (K : ℝ) ^ (δ * (2 * (q : ℝ))) := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
        push_cast
        norm_num
      _ < _ := Real.rpow_lt_self_of_one_lt hK' hδq)

end A331625
