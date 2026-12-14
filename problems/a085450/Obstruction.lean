import OMAStatements.S_oeis_a085450

namespace A085450
open OMA.S_oeis_a085450 Finset

/-- Each prime factor of a witness excludes one entire class of exponents. -/
theorem avoids {n m p : ℕ} (hn : 0 < n) (hm : 1 < m)
    (hw : m ∣ ∑ k ∈ Icc 1 m, pr k ^ n) (hp : p.Prime) (hd : p ∣ m) :
    ¬ p - 1 ∣ n := by
  intro he
  let : Fact p.Prime := ⟨hp⟩
  let j := Nat.count Nat.Prime p + 1
  have hj : j ∈ Icc 1 m := by
    have hc : Nat.count Nat.Prime p < p := by
      rw [Nat.count_eq_card_filter_range]
      conv_rhs => rw [← card_range p]
      apply card_lt_card
      exact ⟨filter_subset _ _, fun h => Nat.not_prime_zero
        (mem_filter.mp (h (mem_range.mpr hp.pos))).2⟩
    have := Nat.le_of_dvd (by omega : 0 < m) hd
    exact mem_Icc.mpr ⟨by unfold j; omega, by unfold j; omega⟩
  have hjp : pr j = p := Nat.nth_count hp
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hw)
  rw [Nat.cast_sum, ← add_sum_erase _ _ hj, Nat.cast_pow, hjp,
      ZMod.natCast_self, zero_pow hn.ne', zero_add] at hs
  have ho : ∀ i ∈ (Icc 1 m).erase j, ((pr i ^ n : ℕ) : ZMod p) = 1 := by
    intro i hi
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    have hlow := (mem_Icc.mp hi').1
    have hq : (pr i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hz : (pr i : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
      intro h
      rw [← hjp, pr, pr] at h
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
      have := (mem_Icc.mp hj).1
      omega
    obtain ⟨t, ht⟩ := he
    rw [Nat.cast_pow, ht, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow]
  rw [sum_congr rfl ho, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hj,
      Nat.card_Icc, Nat.add_sub_cancel, ZMod.natCast_eq_zero_iff] at hs
  have h := Nat.dvd_sub hd hs
  rw [show m - (m - 1) = 1 by omega] at h
  exact hp.not_dvd_one h

/-- For exponents divisible by B!, even the smallest prime factor must exceed B+1. -/
theorem rough {B n m : ℕ} (hn : 0 < n) (hb : B.factorial ∣ n) (hm : 1 < m)
    (hw : m ∣ ∑ k ∈ Icc 1 m, pr k ^ n) : B + 1 < m.minFac := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have := hp.two_le
  by_contra! h
  exact avoids hn hm hw hp (Nat.minFac_dvd m)
    ((Nat.dvd_factorial (by omega) (by omega)).trans hb)

/-- No bounded collection of witnesses suffices, even after discarding any initial segment. -/
theorem escape (B N : ℕ) : ∃ n > N, ∀ m : ℕ, 1 < m → m ≤ B + 1 →
    ¬ m ∣ ∑ k ∈ Icc 1 m, pr k ^ n := by
  have h : N < B.factorial * (N + 1) :=
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (Nat.factorial_pos B))
  refine ⟨_, h, ?_⟩
  intro m hm hb hw
  have hrough := rough (Nat.zero_lt_of_lt h) (dvd_mul_right B.factorial (N+1)) hm hw
  have := Nat.minFac_le (by omega : 0 < m)
  omega

end A085450
