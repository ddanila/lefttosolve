import OMAStatements.S_oeis_a074636
import Alternation

open OMA.S_oeis_a074636

namespace Alternation

theorem tail_orbit (n k : ℕ) (hk : 0 < k) : Orbit k (fun i => b n (k+i)) := by
  intro i
  simp only [← Nat.add_assoc, step]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k+i ≠ 0 by omega)
  rw [← Nat.cast_add, hj]
  simp [b]

/-- Every putative counterexample has arbitrarily late inner and outer
visits, with an explicit bound on waiting for the latter. -/
theorem necessary {n : ℕ} (h : ∀ t : ℕ, 1 ≤ t → b n t ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∃ i : ℕ, b n (k+i) ^ 2 ≤ (k:ℤ)+i) ∧
    (∃ i ≤ Nat.log 4 k + 5, (k:ℤ)+i < b n (k+i) ^ 2) :=
  excursions hk (tail_orbit n k hk) (fun i => h (k+i) (by omega))

#print axioms necessary

theorem within {n k : ℕ} (hk : 576 ≤ k)
    (band : ∀ i ≤ Nat.log 4 k + 7, 2*b n (k+i)^2 ≤ 3*((k:ℤ)+i)) :
    ∃ i ≤ Nat.log 4 k + 6, b n (k+i) = 0 := by
  by_contra! h
  obtain ⟨i, hi, outside⟩ := large_excursion hk (tail_orbit n k (by omega)) h
  exact (band i hi).not_gt outside

private theorem absorbing {n t : ℕ} (ht : 1 ≤ t) (hit : b n t = 0) (j : ℕ) : b n (t+j) = 0 := by
  induction j with
  | zero => exact hit
  | succ j ih =>
    have a := tail_orbit n t ht j
    simp only at a
    rw [a, ih]
    simp [step]

/-- A single short window inside a wider band suffices for termination. -/
theorem window (n : ℕ) :
    (∃ t : ℕ, 1 ≤ t ∧ b n t = 0) ↔
      ∃ k : ℕ, 576 ≤ k ∧ ∀ i ≤ Nat.log 4 k + 7, 2*b n (k+i)^2 ≤ 3*((k:ℤ)+i) := by
  constructor
  · rintro ⟨t, ht, hit⟩
    have stay := absorbing ht hit
    refine ⟨t+576, by omega, fun i _ => ?_⟩
    rw [Nat.add_assoc, stay]
    simp
    omega
  · rintro ⟨k, hk, band⟩
    obtain ⟨i, _, hit⟩ := within hk band
    exact ⟨k+i, by omega, hit⟩

#print axioms within
#print axioms window

theorem envelope (n t : ℕ) (ht : 1 ≤ t) : |b n t| ≤ (max n t : ℕ) := by
  induction t, ht using Nat.le_induction with
  | base => simp [b]
  | succ t ht ih =>
    have eq : b n (t+1) = step t (b n t) := by simpa using tail_orbit n t ht 0
    rw [eq]
    by_cases hx : b n t = 0
    · simp [hx, step]
    by_cases hy : step t (b n t) = 0
    · simp [hy]
    have := envelope_step (by omega : 0 < (t:ℤ)) hx hy
    omega

/-- Each sufficiently late block used by R2 contains an inner visit. -/
theorem inner_block (n m : ℕ) (hm : 5 ≤ m) (hn : n ≤ 4^m) :
    ∃ t : ℕ, 4^m ≤ t ∧ t < 2*4^m ∧ 3*b n t ^ 2 ≤ (t:ℤ) := by
  let k := 4^m
  have hk : 576 ≤ k :=
    le_trans (by decide : 576 ≤ 4^5) (Nat.pow_le_pow_right (by decide) hm)
  have width : m+8 ≤ 2^m := by
    clear hn hk k
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have sq : (2^m)^2 = k := by unfold k; rw [sq, ← mul_pow]; rfl
  have room : 2^m ≤ k := by nlinarith
  let j := k - 2^m
  have start : |b n (k+0)| ≤ (k:ℤ) := by
    simpa [max_eq_right (show n ≤ k from hn)] using envelope n k (by omega)
  have entry : ∃ i ≤ j, b n (k+i)^2 ≤ (k:ℤ)+i := by
    by_contra! h
    have dec := descent (by omega : 0 < k) (tail_orbit n k (by omega)) start j h
    have bound : |b n (k+j)| ≤ ((2^m : ℕ):ℤ) := by unfold j at *; omega
    have sq' : ((2^m : ℕ):ℤ)^2 = k := by exact_mod_cast sq
    have low := pow_le_pow_left₀ (abs_nonneg _) bound 2
    rw [sq_abs, sq'] at low
    have := h j le_rfl
    omega
  obtain ⟨i, hi, small⟩ := entry
  have lg : Nat.log 4 (k+i) < m+1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    unfold j k at *
    omega
  have hb : 2*b n (k+i+0)^2 ≤ 3*((k+i:ℕ):ℤ) := by simp only [add_zero]; omega
  obtain ⟨r, hr, hit⟩ := inner_visit (by omega : 576 ≤ k+i) (tail_orbit n (k+i) (by omega)) hb
  refine ⟨k+i+r, by change k ≤ _; omega, ?_, ?_⟩
  · change _ < 2*k
    unfold j at hi
    omega
  · simpa only [Nat.cast_add] using hit

#print axioms inner_block

/-- A dual test to the excursion count. It suffices to exclude nonzero
small states in one late block, without bounding large excursions there. -/
theorem inner_test (n : ℕ) :
    (∃ t : ℕ, 1 ≤ t ∧ b n t = 0) ↔
      ∃ m : ℕ, 5 ≤ m ∧ n ≤ 4^m ∧ ∀ t : ℕ, 4^m ≤ t → t < 2*4^m →
        b n t ≠ 0 → (t:ℤ) < 3*b n t ^ 2 := by
  constructor
  · rintro ⟨t, ht, hit⟩
    have stay := absorbing ht hit
    let m := n+t+5
    have big : m < 4^m := Nat.lt_pow_self (by decide)
    refine ⟨m, by unfold m; omega, by unfold m at *; omega, ?_⟩
    intro i hi _ nz
    have hti : t ≤ i := by unfold m at *; omega
    exact (nz (by simpa [Nat.add_sub_of_le hti] using stay (i-t))).elim
  · rintro ⟨m, hm, hn, avoid⟩
    obtain ⟨t, ht, hi, small⟩ := inner_block n m hm hn
    exact ⟨t, le_trans (Nat.one_le_pow _ _ (by decide)) ht,
      Classical.byContradiction fun nz => (avoid t ht hi nz).not_ge small⟩

#print axioms inner_test

end Alternation
