namespace A331625

/-- All sufficiently large exponents admit a block beyond L in which each
prescribed prime occurs at least K times and has only logarithmically many
larger factors ahead of it. -/
theorem exists_logarithmic_factor_block (h L : ℕ) (hh : 0 < h) :
    ∃ (p : Fin h → ℕ) (C : ℝ), 0 < C ∧
      ∀ K > max L 0, ∃ k > L, ∀ t : Fin h,
        K ≤ (k + t.val).primeFactorsList.count (p t) ∧
        (↑((k + t.val).primeFactorsList.countP (fun q => decide (p t < q))) : ℝ) ≤
          C * (1 + Real.log K) := by
  obtain ⟨p, B, hB, hhB, hp, _hinj, hcrt, hcop⟩ := exists_fixed_base hh
  obtain ⟨A, hA, hprimeSum⟩ := sum_inv_primes_dyadic
  let C : ℝ := 4 + h * (2 * A * (1 + Real.log B) + 4 * B)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB.le)
  refine ⟨p, C, by dsimp [C]; positivity, ?_⟩
  intro K hK
  have hK0 : 0 < K := (le_max_right L 0).trans_lt hK
  have hKL : L < K := (le_max_left L 0).trans_lt hK
  let M := B ^ K
  have hBM : B ≤ M := by
    simpa [M] using Nat.pow_le_pow_right (by omega : 0 < B) (show 1 ≤ K by omega)
  have hM : 2 ≤ M := hB.trans_le hBM
  have hKM : K ≤ M := by
    exact (Nat.le_of_lt (K.lt_two_pow_self)).trans (Nat.pow_le_pow_left (by omega : 2 ≤ B) K)
  have hhM : h < M := hhB.trans_le hBM
  obtain ⟨a, ha, hprescribed⟩ := hcrt K hK0
  let P := (Nat.primesLE M).filter fun r => ∀ t : Fin h, r ≠ p t
  let q (t : ℕ) := if ht : t < h then p ⟨t, ht⟩ else 0
  have hm2 : M ≤ 2 ^ (B * K) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (B.lt_two_pow_self)) K
  have hPs : ∀ r ∈ P, r.Prime ∧ r.Coprime M := by
    intro r hr
    obtain ⟨hrp, he⟩ := Finset.mem_filter.mp hr
    have hprime := Nat.prime_of_mem_primesLE hrp
    exact ⟨hprime, (hcop r hprime he).pow_right K⟩
  have hrows (x : ℕ) (hx : x < M ^ 2) (t : ℕ) (ht : t < h) :
      let n := a + M + t + M * x
      0 < n ∧ n < M ^ 4 ∧ n < 2 ^ (4 * B * K) ∧
        ∀ r ∈ n.primeFactorsList, q t < r → r ≤ M → r ∈ P := by
    dsimp only
    have hmul : M * x < M ^ 3 := by
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < M)
    have hM3 : 3 * M ≤ M ^ 3 := by
      have hh := Nat.mul_le_mul_left M (show 3 ≤ M ^ 2 by nlinarith)
      nlinarith
    have hM4 : 2 * M ^ 3 ≤ M ^ 4 := by
      have hh := Nat.mul_le_mul_right (M ^ 3) hM
      nlinarith
    have haM : a < M := ha
    have hsize : a + M + t + M * x < M ^ 4 := by omega
    refine ⟨by omega, hsize, hsize.trans_le ?_, ?_⟩
    · calc
        M ^ 4 ≤ (2 ^ (B * K)) ^ 4 := Nat.pow_le_pow_left hm2 4
        _ = 2 ^ (4 * B * K) := by rw [← pow_mul]; congr 1; ring
    · intro r hr hgt hrM
      refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrM, Nat.prime_of_mem_primeFactorsList hr⟩, ?_⟩
      intro u he
      subst r
      let v : Fin h := ⟨t, ht⟩
      have huv : u ≠ v := by
        intro h
        subst u
        simp [q, ht, v] at hgt
      have hdvd := Nat.dvd_of_mem_primeFactorsList hr
      have hbad := (hprescribed (x + 1) v).2 u huv
      apply hbad
      convert hdvd using 1
      dsimp [v]
      ring
  obtain ⟨x, hx, hr⟩ := exists_low_factor_counts (a + M) M (M ^ 2) h (4 * B * K) 4 P
    (by positivity) (by omega) q hPs hrows
  have hsum : (∑ r ∈ P, (r : ℝ)⁻¹) ≤ A * (1 + Real.log (B * K : ℕ)) := by
    apply le_trans _ (hprimeSum (B * K))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Nat.primesLE_mono hm2)) (fun _ _ _ => by positivity)
  have hcard : P.card ≤ M := by
    have hsub : P ⊆ Finset.Icc 1 M := by
      intro r hr
      have hm := Nat.mem_primesLE.mp (Finset.mem_filter.mp hr).1
      exact Finset.mem_Icc.mpr ⟨hm.2.one_le, hm.1⟩
    simpa using Finset.card_le_card hsub
  have herror : (P.card : ℝ) * (4 * B * K : ℕ) / (M ^ 2 : ℕ) ≤ 4 * B := by
    have hMc : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hP' : (P.card : ℝ) ≤ M := by exact_mod_cast hcard
    have hK' : (K : ℝ) ≤ M := by exact_mod_cast hKM
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (M : ℝ) * (4 * B * M) := by gcongr
      _ = _ := by ring
  let k := a + M + M * x
  refine ⟨k, by dsimp [k]; omega, fun t => ?_⟩
  have hdiv := (hprescribed (x + 1) t).1
  have hrowpos : 0 < k + t.val := by dsimp [k]; omega
  have hpval : K ≤ (k + t.val).factorization (p t) := by
    apply (hp t).1.pow_dvd_iff_le_factorization hrowpos.ne' |>.mp
    convert hdiv using 1
    dsimp [k]
    ring
  refine ⟨by simpa only [Nat.primeFactorsList_count_eq] using hpval, ?_⟩
  have hq : q t.val = p t := by simp [q, t.isLt]
  have hn : k + t.val = a + M + t.val + M * x := by dsimp [k]; omega
  rw [hn, ← hq]
  refine (hr t.val t.isLt).trans ?_
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hs : (∑ r ∈ P, (r : ℝ)⁻¹) ≤ A * ((1 + Real.log B) * (1 + Real.log K)) := by
    apply hsum.trans
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    gcongr
    nlinarith [mul_nonneg hlogB hlogK]
  dsimp [C]
  push_cast at herror ⊢
  have hconst : (4 + (h : ℝ) * (2 * (∑ r ∈ P, (r : ℝ)⁻¹) + P.card * (4 * B * K) / (M : ℝ) ^ 2)) ≤
      4 + (h : ℝ) * (2 * (A * ((1 + Real.log B) * (1 + Real.log K))) + 4 * B) := by
    gcongr
  apply hconst.trans
  calc
    _ ≤ 4 * (1 + Real.log K) + (h : ℝ) *
        (2 * (A * ((1 + Real.log B) * (1 + Real.log K))) + 4 * B * (1 + Real.log K)) := by
          apply add_le_add (by linarith) (mul_le_mul_of_nonneg_left _ (by positivity))
          apply add_le_add le_rfl
          exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end A331625
