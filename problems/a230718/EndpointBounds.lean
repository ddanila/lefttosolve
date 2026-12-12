import Mathlib

/-! Endpoint bounds for the consecutive-power suffix equation. -/

open Finset

namespace A230718

private theorem next_power_lower (i r : ℕ) :
    i ^ (r + 1) + (r + 1) * i ^ r ≤ (i + 1) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (i + 1) (r + 1)]
    calc
      _ ≤ (i ^ (r + 1) + (r + 1) * i ^ r) * (i + 1) := by
        rw [show i ^ (r + 1 + 1) = i ^ (r + 1) * i from pow_succ _ _,
          show i ^ (r + 1) = i ^ r * i from pow_succ _ _]
        nlinarith only [Nat.zero_le ((r + 1) * i ^ r)]
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem double_power_le_next {n i : ℕ} (hn : 0 < n) (he : Even n)
    (hi : 5 * i ≤ 6 * n) : 2 * i ^ n ≤ (i + 1) ^ n := by
  obtain ⟨r, hr⟩ := he
  have hr0 : r ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hscale : 5 * i ≤ 12 * (m + 1) := by omega
  have hmul := Nat.mul_le_mul_right (i ^ m) hscale
  have hmain := Nat.mul_le_mul_left 12 (next_power_lower i m)
  have hlam : 17 * i ^ (m + 1) ≤ 12 * (i + 1) ^ (m + 1) := by
    have hmul' : 5 * i ^ (m + 1) ≤ 12 * ((m + 1) * i ^ m) := by
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmul
    nlinarith only [hmain, hmul']
  have hsquare := Nat.pow_le_pow_left hlam 2
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hsquare
  have hn2 : (m + 1) * 2 = n := by omega
  rw [hn2] at hsquare
  norm_num at hsquare
  omega

private theorem suffix_le_endpoint_sub {n k N : ℕ} (hkN : k ≤ N)
    (step : ∀ i ∈ Ico k N, 2 * i ^ n ≤ (i + 1) ^ n) :
    (∑ i ∈ Ico k N, i ^ n) + k ^ n ≤ N ^ n := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hk ih =>
    rw [sum_Ico_succ_top hk]
    have hi := ih fun i hi => step i (mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩)
    have hstep := step N (mem_Ico.mpr ⟨hk, Nat.lt_succ_self _⟩)
    omega

/-- Every even-exponent witness has right endpoint exceeding one plus
six fifths of the exponent. -/
theorem even_endpoint_lower {n N k : ℕ} (hn : 0 < n) (he : Even n)
    (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : 6 * n < 5 * (N - 1) := by
  by_contra! h
  have hsuffix := suffix_le_endpoint_sub (n := n) hkN fun i hi =>
    double_power_le_next hn he
      ((Nat.mul_le_mul_left 5 (show i ≤ N - 1 by have := (mem_Ico.mp hi).2; omega)).trans h)
  have hpos : 0 < k ^ n := pow_pos hk _
  omega

/-- The midpoint estimate for the logarithmic increment improves the
lower endpoint bound by one half. -/
theorem endpoint_log_lower_centered {n N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (n : ℝ) < ((N : ℝ) - 1 / 2) * Real.log 2 := by
  by_contra! h
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep (i : ℕ) (hi : i ∈ Ico k N) : 2 * i ^ n ≤ (i + 1) ^ n := by
    have hi0 : (0 : ℝ) < i := by
      exact_mod_cast hk.trans_le (mem_Ico.mp hi).1
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have him : (0 : ℝ) < (i : ℝ) + 1 / 2 := by positivity
    have hile : (i : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_iff.mpr (mem_Ico.mp hi).2
    have hratio := Real.le_log_one_add_of_nonneg (div_nonneg zero_le_one hi0.le)
    have harg : 1 + 1 / (i : ℝ) = ((i : ℝ) + 1) / i := by field_simp
    rw [harg, Real.log_div hi1.ne' hi0.ne'] at hratio
    have hval : 2 * (1 / (i : ℝ)) / (1 / (i : ℝ) + 2) = 1 / ((i : ℝ) + 1 / 2) := by
      field_simp
      ring
    rw [hval] at hratio
    have hmajor : Real.log 2 ≤ (n : ℝ) / ((i : ℝ) + 1 / 2) := by
      apply (le_div_iff₀ him).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hile]) hlog2).trans h
    have hlogs : Real.log (2 * (i : ℝ) ^ n) ≤ Real.log (((i : ℝ) + 1) ^ n) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hi0.ne'), Real.log_pow, Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n)
      rw [mul_sub, mul_one_div] at hmul
      linarith only [hmul, hmajor]
    have hpow := (Real.log_le_log_iff (by positivity) (pow_pos hi1 _)).mp hlogs
    exact_mod_cast hpow
  have hbound := suffix_le_endpoint_sub hkN hstep
  have hpos : 0 < k ^ n := pow_pos hk _
  omega

/-- A witness requires the endpoint times the natural logarithm of two
to exceed the exponent. -/
theorem endpoint_log_lower {n N k : ℕ} (hk : 0 < k) (hkN : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) : (n : ℝ) < N * Real.log 2 :=
  (endpoint_log_lower_centered hk hkN hs).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (Real.log_nonneg (by norm_num)))

/-- The last t summands bound a geometric sum whose ratio is determined
by the exponent and the endpoint minus t. -/
theorem geometric_suffix_bound {n N k t : ℕ} (htN : t < N) (hkt : k ≤ N - t)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    (∑ j ∈ Icc 1 t, Real.exp (-(n : ℝ) / ((N : ℝ) - t)) ^ j) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht0 : (0 : ℝ) < (N : ℝ) - t := sub_pos.mpr (by exact_mod_cast htN)
  have hpoint (j : ℕ) (hj : j ≤ t) :
      Real.exp (-(n : ℝ) / ((N : ℝ) - t)) ^ j ≤
        (((N - j : ℕ) : ℝ) / N) ^ n := by
    have hjN : j < N := hj.trans_lt htN
    have hj0 : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjN)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hN0 hj0)
    rw [Real.log_div hN0.ne' hj0.ne'] at hlog
    have hlogs : -(j : ℝ) / ((N : ℝ) - j) ≤
        Real.log (((N : ℝ) - j) / N) := by
      rw [Real.log_div hj0.ne' hN0.ne']
      have hident : (N : ℝ) / ((N : ℝ) - j) - 1 = (j : ℝ) / ((N : ℝ) - j) := by
        field_simp
        ring
      rw [hident] at hlog
      rw [neg_div]
      linarith only [hlog]
    have hdenom : (N : ℝ) - t ≤ (N : ℝ) - j := by
      exact sub_le_sub_left (by exact_mod_cast hj) _
    have hratio : (j : ℝ) / ((N : ℝ) - j) ≤ (j : ℝ) / ((N : ℝ) - t) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht0 hdenom
    have hlogm := mul_le_mul_of_nonneg_left
      ((neg_le_neg hratio).trans (by simpa only [neg_div] using hlogs)) (Nat.cast_nonneg n)
    rw [Nat.cast_sub hjN.le, ← Real.exp_nat_mul, ← Real.exp_log (div_pos hj0 hN0),
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [show (j : ℝ) * (-(n : ℝ) / ((N : ℝ) - t)) =
      (n : ℝ) * -((j : ℝ) / ((N : ℝ) - t)) by ring]
    exact hlogm
  let e : Icc 1 t ↪ ℕ :=
    ⟨fun j => N - j.val, fun x y h => Subtype.ext (by
      have hx := (mem_Icc.mp x.property).2
      have hy := (mem_Icc.mp y.property).2
      change N - x.val = N - y.val at h
      omega)⟩
  have hsub : Finset.univ.map e ⊆ Ico k N := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    obtain ⟨hj1, hjt⟩ := mem_Icc.mp j.property
    exact mem_Ico.mpr ⟨by change k ≤ N - j.val; omega, by change N - j.val < N; omega⟩
  have hsum : (∑ i ∈ Ico k N, ((i : ℝ) / N) ^ n) = 1 := by
    have hcast : (∑ i ∈ Ico k N, (i : ℝ) ^ n) = (N : ℝ) ^ n := by exact_mod_cast hs
    simp only [div_pow, ← sum_div, hcast, div_self (pow_ne_zero _ hN0.ne')]
  calc
    _ ≤ ∑ j ∈ Icc 1 t, (((N - j : ℕ) : ℝ) / N) ^ n :=
      sum_le_sum fun j hj => hpoint j (mem_Icc.mp hj).2
    _ = ∑ i ∈ Finset.univ.map e, ((i : ℝ) / N) ^ n := by
      rw [sum_map]
      exact (Finset.sum_coe_sort (Icc 1 t) (fun j : ℕ => (((N - j : ℕ) : ℝ) / N) ^ n)).symm
    _ ≤ _ := hsum ▸ (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity) :
      (∑ i ∈ Finset.univ.map e, ((i : ℝ) / N) ^ n) ≤ ∑ i ∈ Ico k N, ((i : ℝ) / N) ^ n)

private theorem endpoint_upper_of_geometric_test {n N k t : ℕ} {q r : ℝ}
    (htN : t < N) (hlen : k + t ≤ N)
    (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-q))
    (hseries : 1 < ∑ j ∈ Icc 1 t, r ^ j) : q * ((N : ℝ) - t) < n := by
  by_contra! h
  have hN0 : (0 : ℝ) < (N : ℝ) - t := sub_pos.mpr (by exact_mod_cast htN)
  have hg := geometric_suffix_bound htN (by omega : k ≤ N - t) hs
  have hquot : (n : ℝ) / ((N : ℝ) - t) ≤ q :=
    (div_le_iff₀ hN0).mpr h
  have hr' : r ≤ Real.exp (-(n : ℝ) / ((N : ℝ) - t)) := by
    rw [neg_div]
    exact hr.trans (Real.exp_le_exp.mpr (neg_le_neg hquot))
  exact (not_lt_of_ge ((sum_le_sum (fun j (_ : j ∈ Icc 1 t) =>
    pow_le_pow_left₀ hr0 hr' j)).trans hg)) hseries

/-- A witness with at least five summands has right endpoint below
three halves of the exponent plus five. -/
theorem endpoint_upper_of_five_terms {n N k : ℕ} (hk : 0 < k)
    (hlen : k + 5 ≤ N) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    2 * N < 3 * n + 10 := by
  have hexp : Real.exp (2 / 3) < 100 / 51 := by
    have hh := Real.exp_bound' (x := (2 : ℝ) / 3) (by norm_num) (by norm_num)
      (n := 6) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    linarith
  have hr : (51 : ℝ) / 100 ≤ Real.exp (-(2 / 3)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [mul_le_mul_of_nonneg_left hexp.le (show 0 ≤ (51 : ℝ) / 100 by norm_num)]
  have hsums : 1 < ∑ j ∈ Icc 1 5, ((51 : ℝ) / 100) ^ j := by
    rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hb := endpoint_upper_of_geometric_test (t := 5) (by omega) hlen hs
    (by norm_num) hr hsums
  have hb' : (2 : ℝ) * N < 3 * n + 10 := by linarith
  exact_mod_cast hb'

/-- Fourteen summands already constrain the slope of the endpoint window
to less than 10,000 divided by 6,931. -/
theorem endpoint_upper_of_fourteen_terms {n N k : ℕ} (hk : 0 < k)
    (hlen : k + 14 ≤ N) (hs : (∑ i ∈ Ico k N, i ^ n) = N ^ n) :
    6931 * N < 10000 * n + 97034 := by
  have hexp : Real.exp (6931 / 10000) < 50000 / 25001 := by
    have hh := Real.exp_bound' (x := (6931 : ℝ) / 10000) (by norm_num) (by norm_num)
      (n := 10) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    linarith
  have hr : (25001 : ℝ) / 50000 ≤ Real.exp (-(6931 / 10000)) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [mul_le_mul_of_nonneg_left hexp.le
      (show 0 ≤ (25001 : ℝ) / 50000 by norm_num)]
  have hsums : 1 < ∑ j ∈ Icc 1 14, ((25001 : ℝ) / 50000) ^ j := by
    rw [show Icc 1 14 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hb := endpoint_upper_of_geometric_test (t := 14) (by omega) hlen hs
    (by norm_num) hr hsums
  have hb' : (6931 : ℝ) * N < 10000 * n + 97034 := by linarith
  exact_mod_cast hb'

end A230718
