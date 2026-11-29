import OMAStatements.S_oeis_a400649

open Function OMA.S_oeis_a400649

namespace A400649

private def gap (q d : ℕ) : ℕ := d ^ 2 / (2 * (q + d))

private theorem step_eq_gap (q d : ℕ) (hq : 0 < q) :
    step q (q + d) = q + gap q d := by
  have hpos : 0 < q + d := by omega
  unfold step gap
  rw [← Nat.mul_add_div hpos, Nat.div_div_eq_div_mul, mul_comm (q + d) 2]
  rw [show (q + d) * (q + d) + q ^ 2 = (2 * (q + d)) * q + d ^ 2 by ring]
  exact Nat.mul_add_div (by positivity) _ _

private theorem gap_mono (q : ℕ) (hq : 0 < q) : Monotone (gap q) := by
  intro a b hab
  dsimp [gap]
  have hd₁ : 0 < 2 * (q + a) := by omega
  have hd₂ : 0 < 2 * (q + b) := by omega
  apply (Nat.le_div_iff_mul_le hd₂).mpr
  apply Nat.le_of_mul_le_mul_right _ hd₁
  have hc₁ := Nat.mul_le_mul_right (2 * (q + b)) (Nat.div_mul_le_self (a ^ 2) (2 * (q + a)))
  have hc₂ := Nat.mul_le_mul_right (2 * q) (Nat.pow_le_pow_left hab 2)
  have hc₃ := Nat.mul_le_mul_right (2 * a * b) hab
  nlinarith

private theorem gap_antitone_q (q d : ℕ) (hq : 0 < q) : gap (q + 1) d ≤ gap q d := by
  unfold gap
  exact Nat.div_le_div_left (by omega) (by omega)

private theorem gap_succ_le (q d : ℕ) (hq : 0 < q) :
    gap q (d + 1) ≤ gap (q + 1) d + 1 := by
  let m := 2 * (q + 1 + d)
  have hm : 0 < m := by dsimp [m]; omega
  have hsmall : 2 * d + 1 < m := by dsimp [m]; omega
  unfold gap
  rw [show 2 * (q + (d + 1)) = m by dsimp [m]; omega]
  change (d + 1) ^ 2 / m ≤ d ^ 2 / m + 1
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  have hd : d ^ 2 < (d ^ 2 / m + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [show (d + 1) ^ 2 = d ^ 2 + (2 * d + 1) by ring, Nat.succ_eq_add_one,
    show (d ^ 2 / m + 1 + 1) * m = (d ^ 2 / m + 1) * m + m by ring]
  omega

private theorem gap_lt_self (q d : ℕ) (hq : 0 < q) (hd : 0 < d) : gap q d < d := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (q + d))).mpr
  nlinarith [Nat.mul_pos hq hd, Nat.mul_pos hd hd]

private theorem gap_reaches_zero (q : ℕ) (hq : 0 < q) (d : ℕ) :
    ∃ k, (gap q)^[k] d = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · exact ⟨0, hd⟩
    · obtain ⟨k, hk⟩ := ih (gap q d) (gap_lt_self q d hq (by omega))
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private theorem iterate_eq_gap (q d k : ℕ) (hq : 0 < q) :
    (step q)^[k] (q + d) = q + (gap q)^[k] d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_eq_gap _ _ hq]

private theorem square_eq_add_gap (q : ℕ) (hq : 0 < q) : q ^ 2 = q + (q ^ 2 - q) := by
  have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by omega)
  rw [pow_two]
  omega

private theorem firstHit_iff_gap (q k : ℕ) (hq : 0 < q) :
    (step q)^[k] (q ^ 2) = q ↔ (gap q)^[k] (q ^ 2 - q) = 0 := by
  conv_lhs => rw [square_eq_add_gap q hq, iterate_eq_gap _ _ _ hq]
  omega

/-- Every positive square reaches its root, so its first-hit index exists. -/
theorem firstHit_exists (q : ℕ) (hq : 0 < q) : ∃ k, FirstHit q k := by
  obtain ⟨k, hk⟩ := gap_reaches_zero q hq (q ^ 2 - q)
  have he : ∃ j, (step q)^[j] (q ^ 2) = q := ⟨k, (firstHit_iff_gap q k hq).mpr hk⟩
  exact ⟨Nat.find he, Nat.find_spec he, fun i hi => Nat.find_min' he hi⟩

private theorem gaps_coupled (q : ℕ) (hq : 0 < q) (k : ℕ) :
    (gap q)^[k] (q ^ 2 - q) ≤ (gap (q + 1))^[k] ((q + 1) ^ 2 - (q + 1)) + 1 := by
  induction k with
  | zero =>
    change q ^ 2 - q ≤ (q + 1) ^ 2 - (q + 1) + 1
    have h₁ := square_eq_add_gap q hq
    have h₂ := square_eq_add_gap (q + 1) (by omega)
    nlinarith
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (gap_mono q hq ih).trans (gap_succ_le q _ hq)

/-- Advancing the square root by one can save at most one Newton step. -/
theorem firstHit_drop_le_one {q k l : ℕ} (hq : 0 < q)
    (hk : FirstHit q k) (hl : FirstHit (q + 1) l) : k ≤ l + 1 := by
  have hh := gaps_coupled q hq l
  have hzero := (firstHit_iff_gap (q + 1) l (by omega)).mp hl.1
  rw [hzero, zero_add] at hh
  have h₀ : gap q 1 = 0 := Nat.div_eq_of_lt (by omega)
  have hz := (gap_mono q hq hh).trans_eq h₀
  apply hk.2
  apply (firstHit_iff_gap q (l + 1) hq).mpr
  rw [Function.iterate_succ_apply']
  exact Nat.eq_zero_of_le_zero hz

/-- Increasing the square root by one adds at most one Newton step. -/
theorem firstHit_rise_le_one {q k l : ℕ} (hq : 0 < q)
    (hk : FirstHit q k) (hl : FirstHit (q + 1) l) : l ≤ k + 1 := by
  by_cases hsmall : q = 1
  · subst q
    have h₂ : l ≤ 1 := hl.2 (by decide : (step 2)^[1] (2 ^ 2) = 2)
    omega
  have hd : gap (q + 1) ((q + 1) ^ 2 - (q + 1)) ≤ q ^ 2 - q := by
    have he := step_eq_gap (q + 1) ((q + 1) ^ 2 - (q + 1)) (by omega)
    rw [← square_eq_add_gap (q + 1) (by omega)] at he
    have hs : step (q + 1) ((q + 1) ^ 2) = ((q + 1) ^ 2 + 1) / 2 := by
      unfold step
      rw [Nat.div_self (by positivity)]
    rw [hs] at he
    have hbig : 2 * q ≤ q ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right q (by omega)
    have hnum : (q + 1) ^ 2 + 1 ≤ 2 * (q ^ 2 + 1) := by nlinarith
    have hb := Nat.div_le_div_right (c := 2) hnum
    rw [Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide)] at hb
    have hqgap := square_eq_add_gap q hq
    omega
  have hiter (j : ℕ) :
      (gap (q + 1))^[j] (gap (q + 1) ((q + 1) ^ 2 - (q + 1))) ≤
        (gap q)^[j] (q ^ 2 - q) := by
    induction j with
    | zero => exact hd
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((gap_mono (q + 1) (by omega)) ih).trans (gap_antitone_q q _ hq)
  have hzero := (firstHit_iff_gap q k hq).mp hk.1
  have hz := (hiter k).trans_eq hzero
  apply hl.2
  apply (firstHit_iff_gap (q + 1) (k + 1) (by omega)).mpr
  rw [Function.iterate_succ_apply]
  exact Nat.eq_zero_of_le_zero hz

/-- Every strict decrease is exactly one step, as required by the statement. -/
theorem target_iff_infinitely_many_strict_decreases :
    (type_of% @OMA.S_oeis_a400649.main) ↔
      {q : ℕ | 0 < q ∧ ∃ k l, FirstHit q k ∧ FirstHit (q + 1) l ∧ l < k}.Infinite := by
  have he : {q : ℕ | 0 < q ∧ ∃ k, FirstHit q (k + 1) ∧ FirstHit (q + 1) k} =
      {q : ℕ | 0 < q ∧ ∃ k l, FirstHit q k ∧ FirstHit (q + 1) l ∧ l < k} := by
    ext q
    constructor
    · rintro ⟨hq, l, hk, hl⟩
      exact ⟨hq, l + 1, l, hk, hl, Nat.lt_succ_self l⟩
    · rintro ⟨hq, k, l, hk, hl, hlt⟩
      have hb := firstHit_drop_le_one hq hk hl
      have heq : k = l + 1 := by omega
      exact ⟨hq, l, heq ▸ hk, hl⟩
  change Set.Infinite _ ↔ Set.Infinite _
  rw [he]

/-- The largest gap that one step sends to at most m. -/
def inverseGap (q m : ℕ) : ℕ :=
  let t := m + 1
  t + Nat.sqrt (t ^ 2 + 2 * q * t - 1)

private theorem gap_le_iff (q d m : ℕ) (hq : 0 < q) :
    gap q d ≤ m ↔ d ≤ inverseGap q m := by
  let t := m + 1
  have ht : 0 < t := by dsimp [t]; omega
  have hm : 1 ≤ t ^ 2 + 2 * q * t := by
    have hpos : 0 < t ^ 2 + 2 * q * t := by positivity
    omega
  change d ^ 2 / (2 * (q + d)) ≤ m ↔ d ≤ t + Nat.sqrt (t ^ 2 + 2 * q * t - 1)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (q + d))]
  change d ^ 2 < t * (2 * (q + d)) ↔ d ≤ t + Nat.sqrt (t ^ 2 + 2 * q * t - 1)
  by_cases hdt : d ≤ t
  · have hprod := Nat.mul_le_mul_right d hdt
    have hqt := Nat.mul_pos hq ht
    constructor
    · intro _
      omega
    · intro _
      nlinarith
  · have hle : t ≤ d := by omega
    have he : d ≤ t + Nat.sqrt (t ^ 2 + 2 * q * t - 1) ↔
        (d - t) * (d - t) ≤ t ^ 2 + 2 * q * t - 1 := by
      rw [← Nat.le_sqrt]
      omega
    rw [he]
    zify [hle, hm]
    constructor <;> intro h <;> nlinarith

/-- Largest gap that reaches zero after k steps. -/
def limitGap (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => inverseGap q (limitGap q k)

private theorem iterate_gap_zero_iff (q d k : ℕ) (hq : 0 < q) :
    (gap q)^[k] d = 0 ↔ d ≤ limitGap q k := by
  induction k generalizing d with
  | zero => simp [limitGap]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, limitGap]
    exact gap_le_iff q d _ hq

/-- Test whether the original Newton iteration has reached the square root
by comparing its initial gap with the backward threshold. -/
theorem hits_iff_limit (q k : ℕ) (hq : 0 < q) :
    (step q)^[k] (q ^ 2) = q ↔ q ^ 2 - q ≤ limitGap q k :=
  (firstHit_iff_gap q k hq).trans (iterate_gap_zero_iff q _ k hq)

private theorem fixed_at_root (q : ℕ) (hq : 0 < q) : step q q = q := by
  have he := step_eq_gap q 0 hq
  simpa [gap] using he

private theorem hit_after_first {q k l : ℕ} (hq : 0 < q)
    (hk : FirstHit q k) (hle : k ≤ l) : (step q)^[l] (q ^ 2) = q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm k a, Function.iterate_add_apply, hk.1]
  exact Function.iterate_fixed (fixed_at_root q hq) a

/-- The conjecture is equivalent to infinitely many strict crossings of
the paired backward thresholds at a common iteration count. -/
theorem target_iff_threshold_crossings :
    (type_of% @OMA.S_oeis_a400649.main) ↔
      {q : ℕ | 0 < q ∧ ∃ k, limitGap q k < q ^ 2 - q ∧
        (q + 1) ^ 2 - (q + 1) ≤ limitGap (q + 1) k}.Infinite := by
  rw [target_iff_infinitely_many_strict_decreases]
  have he : {q : ℕ | 0 < q ∧ ∃ k l, FirstHit q k ∧ FirstHit (q + 1) l ∧ l < k} =
      {q : ℕ | 0 < q ∧ ∃ k, limitGap q k < q ^ 2 - q ∧
        (q + 1) ^ 2 - (q + 1) ≤ limitGap (q + 1) k} := by
    ext q
    constructor
    · rintro ⟨hq, k, l, hk, hl, hlt⟩
      refine ⟨hq, l, lt_of_not_ge (fun hb => ?_), (hits_iff_limit (q + 1) l (by omega)).mp hl.1⟩
      exact hlt.not_ge (hk.2 ((hits_iff_limit q l hq).mpr hb))
    · rintro ⟨hq, j, hj, hj'⟩
      obtain ⟨k, hk⟩ := firstHit_exists q hq
      obtain ⟨l, hl⟩ := firstHit_exists (q + 1) (by omega)
      have hl_le : l ≤ j := hl.2 ((hits_iff_limit (q + 1) j (by omega)).mpr hj')
      have hj_lt : j < k := lt_of_not_ge fun h =>
        hj.not_ge ((hits_iff_limit q j hq).mp (hit_after_first hq hk h))
      exact ⟨hq, k, l, hk, hl, hl_le.trans_lt hj_lt⟩
  rw [he]

end A400649
