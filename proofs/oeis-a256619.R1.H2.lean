import OMAReductions.R_oeis_a256619_R1
import Mathlib

open OMA.S_oeis_a256619

private def endpoint (n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 n, (Nat.sqrt (8 * (k - 1)) + 1) / 2

private theorem endpoint_eq (n : ℕ) : b n = endpoint n := by
  unfold b endpoint
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  have e : (1 / 2 : ℝ) + Real.sqrt (2 * (k : ℝ) - 2) =
      (Real.sqrt ((8 * (k - 1) : ℕ) : ℝ) + 1) / (↑(2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hk1]
    norm_num only [Nat.cast_ofNat, Nat.cast_one]
    rw [show (8 : ℝ) * (k - 1) = 2^2 * (2 * k - 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [e, Nat.floor_div_natCast, Nat.floor_add_one (by positivity),
    Real.nat_floor_real_sqrt_eq_nat_sqrt]

-- A prime survives each test. The tests need only exclude the listed intervals.
private def survives (p : ℕ) : Bool :=
  2 ≤ p && (List.range 192).all (fun d => decide (d ≤ 1 ∨ p ≤ d ∨ p % d ≠ 0))

private theorem certify (n : ℕ) (hn : 0 < n)
    (test : (List.range' (endpoint n) (endpoint (n+1) - endpoint n)).all
      (fun p => !survives p) = true) :
    0 < n ∧ ∀ p : ℕ, p.Prime → ¬ (b n ≤ p ∧ p < b (n+1)) := by
  refine ⟨hn, ?_⟩
  intro p hp h
  simp only [endpoint_eq] at h
  have ok : survives p = true := by
    simp only [survives, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : p % d = 0
    · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with rfl | rfl <;> omega
    · exact Or.inr (Or.inr hd)
  have no := List.all_eq_true.mp test p (by simp only [List.mem_range'_1]; omega)
  simp [ok] at no

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a256619_R1.H2 := by
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply certify <;> decide +kernel
