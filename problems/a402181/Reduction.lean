import OMAStatements.S_oeis_a402181

open OMA.S_oeis_a402181

namespace A402181

private theorem powerOfTwo_iff (a : ℕ) : (∃ m : ℕ, a = 2 ^ m) ↔ a = 2 ^ a.log2 := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [Nat.log2_two_pow]
  · exact fun h => ⟨_, h⟩

private instance : DecidablePred Q := fun k =>
  decidable_of_iff _ (powerOfTwo_iff (Nat.digits 10 (2 ^ k)).sum).symm

private instance : DecidablePred P := fun k =>
  let digits := Nat.digits 10 (2 ^ k)
  decidable_of_iff _
    (exists_or.trans
      ((powerOfTwo_iff (cat digits.sum digits.prod)).or
        (powerOfTwo_iff (cat digits.prod digits.sum)))).symm

private theorem pPrefix : Nat.count P 85 = 1 := by decide
private theorem qPrefix : Nat.count Q 85 = 6 := by decide

/-- A zero digit makes the two membership conditions equivalent. -/
theorem equivalent_of_zero (k : ℕ) (hz : 0 ∈ Nat.digits 10 (2 ^ k)) : P k ↔ Q k := by
  have hp : (Nat.digits 10 (2 ^ k)).prod = 0 := List.prod_eq_zero_iff.mpr hz
  unfold P Q
  simp only [hp, cat, Nat.digits_zero, List.length_nil, max_eq_left (Nat.zero_le 1),
    pow_one, add_zero, zero_mul, zero_add]
  constructor
  · rintro ⟨m, he | he⟩
    · have hd : 5 ∣ (2 : ℕ) ^ m := he ▸
        dvd_mul_of_dvd_right (by decide : 5 ∣ 10) _
      exact False.elim ((by decide : ¬ 5 ∣ (2 : ℕ)) (Nat.Prime.dvd_of_dvd_pow (by decide) hd))
    · exact ⟨m, he⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Or.inr hm⟩

/-- Once tail membership agrees, the checked finite prefixes determine the index shift. -/
theorem target_of_tail_agreement (htail : ∀ k ≥ 85, P k ↔ Q k) :
    type_of% @OMA.S_oeis_a402181.main := by
  have hc (k : ℕ) (hk : 85 ≤ k) : Nat.count Q k = Nat.count P k + 5 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rw [Nat.add_zero, pPrefix, qPrefix]
    | succ d ih =>
      change Nat.count Q (85 + d + 1) = Nat.count P (85 + d + 1) + 5
      have hr := ih (by omega)
      rw [Nat.count_succ, Nat.count_succ, hr]
      by_cases h : P (85 + d)
      · rw [if_pos h, if_pos ((htail _ (by omega)).mp h)]
      · rw [if_neg h, if_neg (fun hq => h ((htail _ (by omega)).mpr hq))]
  have nth_rank (p : ℕ → Prop) [DecidablePred p] {i : ℕ}
      (h : Nat.nth p i ≠ 0) : Nat.count p (Nat.nth p i) = i :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero h)
  have nth_ge (p : ℕ → Prop) [DecidablePred p] {i : ℕ}
      (hi : Nat.count p 85 ≤ i) (h : Nat.nth p i ≠ 0) : 85 ≤ Nat.nth p i := by
    by_contra! hlt
    have hs := Nat.count_succ p (Nat.nth p i)
    rw [if_pos (Nat.nth_mem_of_ne_zero h), nth_rank p h] at hs
    have hm := Nat.count_monotone p (show Nat.nth p i + 1 ≤ 85 by omega)
    omega
  intro n hn
  by_cases hp : Nat.nth P (n - 1) = 0
  · by_contra hne
    have hq : Nat.nth Q (n + 4) ≠ 0 := fun hh => hne (hp.trans hh.symm)
    have hge := nth_ge Q (i := n + 4) (by rw [qPrefix]; omega) hq
    have hr := hc _ hge
    rw [nth_rank Q hq] at hr
    have hm := (htail _ hge).mpr (Nat.nth_mem_of_ne_zero hq)
    have he := Nat.nth_count (p := P) hm
    rw [show Nat.count P (Nat.nth Q (n + 4)) = n - 1 by omega] at he
    exact hne he
  · have hge := nth_ge P (i := n - 1) (by rw [pPrefix]; omega) hp
    have hr := hc _ hge
    rw [nth_rank P hp] at hr
    have hm := (htail _ hge).mp (Nat.nth_mem_of_ne_zero hp)
    have he := Nat.nth_count (p := Q) hm
    rw [show Nat.count Q (Nat.nth P (n - 1)) = n + 4 by omega] at he
    exact he.symm

/-- The exact conjecture is equivalent to agreement of the tail predicates. -/
theorem target_iff_tail_agreement :
    (type_of% @OMA.S_oeis_a402181.main) ↔ ∀ k ≥ 85, P k ↔ Q k := by
  refine ⟨fun h k hk => ?_, target_of_tail_agreement⟩
  constructor
  · intro hp
    have hc : 1 ≤ Nat.count P k := pPrefix.symm.le.trans (Nat.count_monotone P hk)
    have he := h (Nat.count P k + 1) (by omega)
    rw [Nat.add_sub_cancel, Nat.nth_count hp] at he
    exact he.symm ▸ Nat.nth_mem_of_ne_zero (show Nat.nth Q (Nat.count P k + 1 + 4) ≠ 0 by omega)
  · intro hq
    have hc : 6 ≤ Nat.count Q k := qPrefix.symm.le.trans (Nat.count_monotone Q hk)
    have he := h (Nat.count Q k - 4) (by omega)
    rw [Nat.sub_add_cancel (by omega), Nat.nth_count hq] at he
    exact he ▸ Nat.nth_mem_of_ne_zero (show Nat.nth P (Nat.count Q k - 4 - 1) ≠ 0 by omega)

/-- The largest zero-free power conjecture implies the exact shifted enumeration. -/
theorem target_of_zero_free_bound
    (hzero : ∀ k > 86, 0 ∈ Nat.digits 10 (2 ^ k)) :
    type_of% @OMA.S_oeis_a402181.main := by
  apply target_of_tail_agreement
  intro k hk
  by_cases h : 86 < k
  · exact equivalent_of_zero k (hzero k h)
  · interval_cases k <;> decide

end A402181
