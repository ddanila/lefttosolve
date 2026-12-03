open Filter Topology
open OMA.S_oeis_a182167 (a freq)

namespace A182167

theorem fibonacci_prefix_bound (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (((Finset.range N).filter (fun n => a n = k)).card : ℝ) ≤ N * ρ + C := by
  let M : ℝ := 2 / ρ
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (16 * (M + 1) / ρ)
  have hBp : (0 : ℝ) < B := lt_trans (by positivity) hB
  obtain ⟨cutoff, hcover⟩ := fibonacci_residue_cover B
  obtain ⟨P, hp, hsumlo, hsumhi⟩ := exists_controlled_prime_reciprocal_sum cutoff hM.le
  have hlocal (p : ℕ) (hm : p ∈ P) :
      ∃ q : ℕ, ∃ residues : Finset ℕ,
        p * B < q ∧ residues.card ≤ 8 ∧
        ∀ n : ℕ, p ∣ n → a n = k → n % q ∈ residues :=
    hcover p (hp p hm).1 (hp p hm).2 k
  choose! q residues hq hc hr using hlocal
  let C : ℝ := ((∏ p ∈ P, p).totient : ℝ) + 8 * P.card
  refine ⟨C, by dsimp [C]; positivity, fun N => ?_⟩
  have hexp : Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) ≤ ρ / 2 := by
    calc
      _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (neg_le_neg hsumlo)
      _ = (Real.exp M)⁻¹ := Real.exp_neg M
      _ ≤ M⁻¹ := inv_anti₀ hM (by linarith [Real.add_one_le_exp M])
      _ = _ := by simp [M, div_eq_mul_inv, mul_comm]
  have hsum : ∑ p ∈ P, 8 / (q p : ℝ) ≤ ρ / 2 := by
    calc
      _ ≤ ∑ p ∈ P, (8 / (B : ℝ)) * (p : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hm
        have hprod : (p : ℝ) * B ≤ q p := by exact_mod_cast (hq p hm).le
        have hpp : 0 < (p : ℝ) := by exact_mod_cast (hp p hm).1.pos
        calc
          _ ≤ 8 / ((p : ℝ) * B) := div_le_div_of_nonneg_left (by norm_num)
            (mul_pos hpp hBp) hprod
          _ = _ := by ring
      _ ≤ (8 / (B : ℝ)) * (M + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsumhi (by positivity)
      _ ≤ _ := by
        have hmul := (div_lt_iff₀ hρ).mp hB
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hBp).mpr
        linarith
  refine (split_prefix_real_bound P (fun p hm => (hp p hm).1)
    (fun n => a n = k) q residues hc hr N).trans ?_
  have hcoeff : Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
      ∑ p ∈ P, 8 / (q p : ℝ) ≤ ρ := by linarith
  have := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg N)
  dsimp [C]
  linarith

theorem fibonacci_frequency_zero (k : ℕ) :
    Tendsto (fun N : ℕ => (freq k (N + 1) : ℝ) / (N + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := fibonacci_prefix_bound k (show 0 < ε / 4 by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨K, fun N hN => ?_⟩
  have hc : (freq k (N + 1) : ℝ) ≤ (N + 2 : ℕ) * (ε / 4) + C := by
    refine le_trans ?_ (hbound (N + 2))
    exact_mod_cast Finset.card_le_card (show
      (Finset.Icc 1 (N + 1)).filter (fun n => a n = k) ⊆
        (Finset.range (N + 2)).filter (fun n => a n = k) from by
          intro n hn
          obtain ⟨hn, hk⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2), hk⟩)
  have hNreal : (K : ℝ) ≤ N := by exact_mod_cast hN
  have hlarge : 2 * C < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hK.trans_le hNreal)
  have hden : 0 < (N : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hden]
  push_cast at hc
  nlinarith

end A182167

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182167.main) := by
  intro h
  obtain ⟨i, hi⟩ := h 4 (fun m => by
    rw [(A182167.fibonacci_frequency_zero 4).limsup_eq,
      (A182167.fibonacci_frequency_zero m).limsup_eq])
  by_cases hsmall : i ≤ 4
  · interval_cases i <;> norm_num [Nat.fib] at hi
  · have hbig := Nat.fib_mono (show 5 ≤ i by omega)
    change 5 ≤ Nat.fib i at hbig
    omega
