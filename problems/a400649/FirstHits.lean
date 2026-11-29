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

/-- The real-valued error update before rounding. -/
noncomputable def realGap (q d : ℝ) : ℝ := d ^ 2 / (2 * (q + d))

private theorem realGap_diff_bounds {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ realGap q b - realGap q a ∧
      realGap q b - realGap q a ≤ (b - a) / 2 := by
  have hqa : 0 < q + a := by linarith
  have hqb : 0 < q + b := by linarith
  have hb : 0 ≤ b := ha.trans hab
  have he : realGap q b - realGap q a =
      (b - a) * (q * (a + b) + a * b) / (2 * (q + a) * (q + b)) := by
    unfold realGap
    field_simp
    ring
  have he' : realGap q b - realGap q a =
      (b - a) / 2 - q ^ 2 * (b - a) / (2 * (q + a) * (q + b)) := by
    rw [he]
    field_simp
    ring
  constructor
  · rw [he]
    positivity
  · rw [he']
    exact sub_le_self _ (by positivity)

private theorem realGap_rounds (q d : ℕ) (hq : 0 < q) :
    (gap q d : ℝ) ≤ realGap q d ∧ realGap q d < (gap q d : ℝ) + 1 := by
  have hd : 0 < 2 * (q + d) := by omega
  have hd' : (0 : ℝ) < 2 * ((q : ℝ) + d) := by positivity
  have hc : d ^ 2 < (gap q d + 1) * (2 * (q + d)) :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (gap q d))
  constructor
  · have hb := Nat.cast_div_le (α := ℝ) (m := d ^ 2) (n := 2 * (q + d))
    change (gap q d : ℝ) ≤ (↑(d ^ 2) : ℝ) / ↑(2 * (q + d)) at hb
    push_cast at hb
    exact hb
  · unfold realGap
    apply (div_lt_iff₀ hd').mpr
    exact_mod_cast hc

/-- The exact real gap from the same initial value differs from the
integer gap by less than two at every iteration. -/
theorem iterated_rounding_bound (q k : ℕ) (hq : 0 < q) :
    let D := (((gap q)^[k] (q ^ 2 - q) : ℕ) : ℝ)
    let E := (realGap q)^[k] (q ^ 2 - q : ℕ)
    D ≤ E ∧ E < D + 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let d := (gap q)^[k] (q ^ 2 - q)
    let e := (realGap q)^[k] (q ^ 2 - q : ℕ)
    have hround := realGap_rounds q d hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hdiff := realGap_diff_bounds hq' (Nat.cast_nonneg d) ih.1
    constructor <;> linarith [hround.1, hround.2, hdiff.1, hdiff.2, ih.2]

private theorem realGap_scale {q : ℝ} (hq : 0 < q) (r : ℝ) (hr : 0 ≤ r) :
    realGap q (q * r) = q * realGap 1 r := by
  have hqr : 0 < q + q * r := by positivity
  have h1r : 0 < 1 + r := by linarith
  unfold realGap
  field_simp

private theorem realGap_iterate_nonneg {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ (realGap q)^[k] r := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold realGap
    positivity

private theorem realGap_iterate_scale (q k : ℕ) (hq : 0 < q) :
    (realGap q)^[k] (q ^ 2 - q : ℕ) =
      q * (realGap 1)^[k] ((q : ℝ) - 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have he := square_eq_add_gap q hq
    rw [Nat.cast_sub (show q ≤ q ^ 2 by omega), Nat.cast_pow]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact realGap_scale hq' _ (realGap_iterate_nonneg (by norm_num) (by linarith) k)

private theorem realGap_iterate_mono_q (q k : ℕ) (hq : 0 < q) :
    (realGap q)^[k] (q ^ 2 - q : ℕ) ≤
      (realGap (q + 1 : ℕ))^[k] ((q + 1) ^ 2 - (q + 1) : ℕ) := by
  rw [realGap_iterate_scale q k hq, realGap_iterate_scale (q + 1) k (by omega)]
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbounds (j : ℕ) :
      0 ≤ (realGap 1)^[j] ((q : ℝ) - 1) ∧
        (realGap 1)^[j] ((q : ℝ) - 1) ≤
          (realGap 1)^[j] (((q + 1 : ℕ) : ℝ) - 1) := by
    induction j with
    | zero => simp [hq₁]
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · have ha := ih.1
        unfold realGap
        positivity
      · have h := (realGap_diff_bounds (by norm_num : (0 : ℝ) < 1) ih.1 ih.2).1
        linarith
  exact mul_le_mul (by push_cast; linarith) (hbounds k).2 (hbounds k).1 (by positivity)

/-- At the earlier first-hit time of a dip, both real gaps lie in [1, 2). -/
theorem dip_rounding_window {q k : ℕ} (hq : 0 < q)
    (hk : FirstHit q (k + 1)) (hl : FirstHit (q + 1) k) :
    1 ≤ (realGap q)^[k] (q ^ 2 - q : ℕ) ∧
      (realGap q)^[k] (q ^ 2 - q : ℕ) ≤
        (realGap (q + 1 : ℕ))^[k] ((q + 1) ^ 2 - (q + 1) : ℕ) ∧
      (realGap (q + 1 : ℕ))^[k] ((q + 1) ^ 2 - (q + 1) : ℕ) < 2 := by
  have hlo : 1 ≤ (gap q)^[k] (q ^ 2 - q) := by
    by_contra! h
    have hz : (gap q)^[k] (q ^ 2 - q) = 0 := by omega
    have hit := (firstHit_iff_gap q k hq).mpr hz
    have := hk.2 hit
    omega
  have hhi := (firstHit_iff_gap (q + 1) k (by omega)).mp hl.1
  have hb := iterated_rounding_bound q k hq
  have hb' := iterated_rounding_bound (q + 1) k (by omega)
  dsimp only at hb hb'
  rw [hhi] at hb'
  constructor
  · exact (by exact_mod_cast hlo : (1 : ℝ) ≤ ((gap q)^[k] (q ^ 2 - q) : ℕ)).trans hb.1
  · exact ⟨realGap_iterate_mono_q q k hq, by simpa using hb'.2⟩

private noncomputable def ratio (q d : ℝ) : ℝ := d / (2 * q + d)

private theorem ratio_square {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    ratio q (realGap q d) = (ratio q d) ^ 2 := by
  have hqd : 0 < q + d := by linarith
  have hden : 0 < 2 * q + d := by linarith
  unfold ratio realGap
  field_simp
  ring

/-- The normalized error in the unrounded orbit is repeatedly squared. -/
theorem exact_real_gap_ratio (q k : ℕ) (hq : 0 < q) :
    ratio q ((realGap q)^[k] (q ^ 2 - q : ℕ)) =
      (((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ (2 ^ k) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, pow_one]
    have he := square_eq_add_gap q hq
    have hqle : q ≤ q ^ 2 := by omega
    unfold ratio
    rw [Nat.cast_sub hqle, Nat.cast_pow]
    have hden : 0 < (q : ℝ) + 1 := by positivity
    have hprod : 0 < (q : ℝ) * ((q : ℝ) + 1) := mul_pos hq' hden
    have hs : 2 * (q : ℝ) + ((q : ℝ) ^ 2 - q) = q * ((q : ℝ) + 1) := by ring
    rw [hs]
    field_simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ratio_square hq' (realGap_iterate_nonneg hq' (Nat.cast_nonneg _) k),
      ih, pow_succ (2 : ℕ) k, pow_mul]

private theorem realGap_diff_le_square_diff {q a b : ℝ}
    (hq : 0 < q) (ha : 0 ≤ a) (hab : a ≤ b) :
    realGap q b - realGap q a ≤ (b - a) * (a + b) / (2 * q) := by
  have hb := ha.trans hab
  have hsmall : a ^ 2 / (2 * (q + b)) ≤ realGap q a := by
    unfold realGap
    apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
    linarith
  have hfactor : 0 ≤ (b - a) * (a + b) :=
    mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)
  calc
    realGap q b - realGap q a ≤ realGap q b - a ^ 2 / (2 * (q + b)) :=
      sub_le_sub_left hsmall _
    _ = (b - a) * (a + b) / (2 * (q + b)) := by
      unfold realGap
      rw [← sub_div]
      congr 1
      ring
    _ ≤ (b - a) * (a + b) / (2 * q) := by
      apply div_le_div_of_nonneg_left hfactor (by positivity)
      linarith

/-- If the integer orbit has hit the root at a positive iteration,
the real gap is within one plus a term of order q^(-1/2) of zero. -/
theorem real_gap_bound_at_hit {q k : ℕ} (hq : 0 < q) (hit : (step q)^[k + 1] (q ^ 2) = q) :
    (realGap q)^[k + 1] (q ^ 2 - q : ℕ) <
      1 + (2 * (Nat.sqrt (2 * q) : ℝ) + 4) / (q : ℝ) := by
  let d := (gap q)^[k] (q ^ 2 - q)
  let e := (realGap q)^[k] (q ^ 2 - q : ℕ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hz := (firstHit_iff_gap q (k + 1) hq).mp hit
  rw [Function.iterate_succ_apply'] at hz
  change gap q d = 0 at hz
  have hd : d ≤ 1 + Nat.sqrt (2 * q) := by
    have h := (gap_le_iff q d 0 hq).mp (Nat.le_of_eq hz)
    simpa [inverseGap, show 1 + 2 * q - 1 = 2 * q by omega] using h
  have hd' : (d : ℝ) ≤ 1 + (Nat.sqrt (2 * q) : ℝ) := by exact_mod_cast hd
  have hr := iterated_rounding_bound q k hq
  change (d : ℝ) ≤ e ∧ e < (d : ℝ) + 2 at hr
  have hround := (realGap_rounds q d hq).2
  rw [hz, Nat.cast_zero, zero_add] at hround
  have hdiff := realGap_diff_le_square_diff hq' (Nat.cast_nonneg d) hr.1
  have hn : (d : ℝ) + e < 2 * (Nat.sqrt (2 * q) : ℝ) + 4 := by linarith [hr.2]
  have hprod : (e - (d : ℝ)) * ((d : ℝ) + e) <
      2 * (2 * (Nat.sqrt (2 * q) : ℝ) + 4) := by
    have hn₀ : 0 ≤ (d : ℝ) + e := by
      have := Nat.cast_nonneg (α := ℝ) d
      linarith [hr.1]
    have hle := mul_le_mul_of_nonneg_right (show e - (d : ℝ) ≤ 2 by linarith [hr.2]) hn₀
    linarith
  have hfrac : (e - (d : ℝ)) * ((d : ℝ) + e) / (2 * q) <
      (2 * (Nat.sqrt (2 * q) : ℝ) + 4) / q := by
    calc
      _ < (2 * (2 * (Nat.sqrt (2 * q) : ℝ) + 4)) / (2 * q) :=
        div_lt_div_of_pos_right hprod (by positivity)
      _ = _ := by ring
  rw [Function.iterate_succ_apply']
  change realGap q e < _
  linarith

/-- A dip fits in a window above one whose width tends to zero. -/
theorem dip_sharper_window {q k : ℕ} (hq : 0 < q) (hk : FirstHit q (k + 1))
    (hl : FirstHit (q + 1) k) :
    1 ≤ (realGap q)^[k] (q ^ 2 - q : ℕ) ∧
      (realGap (q + 1 : ℕ))^[k] ((q + 1) ^ 2 - (q + 1) : ℕ) <
        1 + (2 * (Nat.sqrt (2 * (q + 1)) : ℝ) + 4) / ((q + 1 : ℕ) : ℝ) := by
  refine ⟨(dip_rounding_window hq hk hl).1, ?_⟩
  cases k with
  | zero =>
    have hz := hl.1
    change (q + 1) ^ 2 = q + 1 at hz
    nlinarith
  | succ k => exact real_gap_bound_at_hit (by omega) hl.1

/-- If the one-step zero threshold stays unchanged, a dip is exactly
a visit to the two consecutive gaps straddling that threshold. -/
theorem dip_iff_adjacent_penultimate_gaps {q : ℕ} (hq : 0 < q)
    (hsame : inverseGap (q + 1) 0 = inverseGap q 0) :
    (∃ k, FirstHit q (k + 1) ∧ FirstHit (q + 1) k) ↔
      ∃ j, (gap q)^[j] (q ^ 2 - q) = inverseGap q 0 + 1 ∧
        (gap (q + 1))^[j] ((q + 1) ^ 2 - (q + 1)) = inverseGap q 0 := by
  let M := inverseGap q 0
  constructor
  · rintro ⟨k, hk, hl⟩
    cases k with
    | zero =>
      have h := hl.1
      change (q + 1) ^ 2 = q + 1 at h
      nlinarith
    | succ j =>
      let a := (gap q)^[j] (q ^ 2 - q)
      let b := (gap (q + 1))^[j] ((q + 1) ^ 2 - (q + 1))
      have hcouple : a ≤ b + 1 := gaps_coupled q hq j
      have hb := (firstHit_iff_gap (q + 1) (j + 1) (by omega)).mp hl.1
      rw [Function.iterate_succ_apply'] at hb
      change gap (q + 1) b = 0 at hb
      have hbM := (gap_le_iff (q + 1) b 0 (by omega)).mp (Nat.le_of_eq hb)
      rw [hsame] at hbM
      change b ≤ M at hbM
      have haM : M < a := by
        by_contra! ha
        have h := Nat.eq_zero_of_le_zero ((gap_le_iff q a 0 hq).mpr ha)
        have hit : (step q)^[j + 1] (q ^ 2) = q := by
          apply (firstHit_iff_gap q (j + 1) hq).mpr
          rw [Function.iterate_succ_apply']
          exact h
        have := hk.2 hit
        omega
      exact ⟨j, by change a = M + 1; omega, by change b = M; omega⟩
  · rintro ⟨j, ha, hb⟩
    have hnot : (step q)^[j + 1] (q ^ 2) ≠ q := by
      intro h
      have hz := (firstHit_iff_gap q (j + 1) hq).mp h
      rw [Function.iterate_succ_apply', ha] at hz
      have := (gap_le_iff q (M + 1) 0 hq).mp (Nat.le_of_eq hz)
      change M + 1 ≤ M at this
      omega
    have hh : (step (q + 1))^[j + 1] ((q + 1) ^ 2) = q + 1 := by
      apply (firstHit_iff_gap (q + 1) (j + 1) (by omega)).mpr
      rw [Function.iterate_succ_apply', hb]
      exact Nat.eq_zero_of_le_zero ((gap_le_iff (q + 1) M 0 (by omega)).mpr hsame.ge)
    obtain ⟨k, hk⟩ := firstHit_exists q hq
    obtain ⟨l, hl⟩ := firstHit_exists (q + 1) (by omega)
    have hk_gt : j + 1 < k := lt_of_not_ge fun hk_le =>
      hnot (hit_after_first hq hk hk_le)
    have hl_le : l ≤ j + 1 := hl.2 hh
    have hd := firstHit_drop_le_one hq hk hl
    have he : k = l + 1 := by omega
    exact ⟨l, he ▸ hk, hl⟩

end A400649
