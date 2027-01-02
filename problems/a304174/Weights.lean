import Mathlib

/-!
Relative weights of odd departures before and after the smallest high
odd value. Units are millionths. The two tables are computed from
integer powers, with upward rounding at each term.
-/
namespace LongPath

def down (k : ℕ) := k*158496250/100000000
def up (k : ℕ) := (k*158496251+28900)/100000000

def powers : ℕ → Bool
  | 0 => true
  | k+1 =>
      Nat.ble (2^down (k+1)) (3^(k+1)) &&
      Nat.ble (3^(k+1)*5001+1) (2^(up (k+1)+1)*5000) && powers k

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem powers_ok : powers 2093 = true := by decide +kernel

theorem control {k n : ℕ} (h : powers n = true) (le : k ≤ n) :
    2^down k ≤ 3^k ∧ 3^k*5001 < 2^(up k + 1)*5000 := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    decide
  | succ n ih =>
    rw [powers, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le le with rfl|e
    · exact ⟨h.1.1, h.1.2⟩
    · exact ih h.2 (by omega)

def leftNat (k : ℕ) :=
  let v := 3^k
  (v*1000200) / (2^(down k+1)) + 1

def rightNat (k : ℕ) :=
  let v := 3^k
  2^(up k) * 1000000 / v + 1

def partialSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSum f k + f (k+1)

def verify (f : ℕ → ℕ) (u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, v => Nat.ble v (721500*(k+1)+u) && verify f u k (v - f (k+1))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem cert : verify leftNat 263000 2093 (partialSum leftNat 2093) = true ∧
    verify rightNat 827000 2093 (partialSum rightNat 2093) = true := by
  decide +kernel

theorem certificate_bound {f : ℕ → ℕ} {u k n : ℕ}
    (h : verify f u n (partialSum f n) = true) (le : k ≤ n) : partialSum f k ≤ 721500*k+u := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    simp [this,partialSum]
  | succ n ih =>
    rw [verify, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le le with rfl|e
    · exact h.1
    · have h' := h.2
      rw [partialSum, Nat.add_sub_cancel] at h'
      exact ih h' (by omega)

def L (k : ℕ) : ℚ := (leftNat k : ℚ)/1000000
def R (k : ℕ) : ℚ := (rightNat k : ℚ)/1000000

theorem add_partialSum (f : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (f (j+1) : ℚ) / 1000000) = (partialSum f k : ℚ) / 1000000 := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih => rw [partialSum, Nat.cast_add, add_div, Finset.sum_range_succ, ih]

theorem total (l r : ℕ) (h : l+r ≤ 2090) :
    1 + (∑ j ∈ Finset.range l, L (j+1)) + (∑ j ∈ Finset.range r, R (j+1)) ≤ 15101/10 := by
  unfold L R
  rw [add_partialSum, add_partialSum]
  have l' := certificate_bound cert.1 (show l ≤ 2093 by omega)
  have r' := certificate_bound cert.2 (show r ≤ 2093 by omega)
  have m : ((partialSum leftNat l : ℚ) + partialSum rightNat r) ≤ 1509100000 := by
    exact_mod_cast (show partialSum leftNat l + partialSum rightNat r ≤ 1509100000 by omega)
  linarith

theorem left_ge (k : ℕ) :
    5001/5000 * (3:ℚ)^k / 2^(down k+1) ≤ L k := by
  let d := (2:ℕ)^(down k+1)
  have m : (3:ℕ)^k * 1000200 ≤ leftNat k * d :=
    (Nat.lt_mul_div_succ (3^k * 1000200) (show 0 < d by unfold d; positivity)).le.trans_eq (Nat.mul_comm _ _)
  have p : (3:ℚ)^k * 1000200 ≤ leftNat k * (2:ℚ)^(down k+1) := by
    unfold d at m
    exact_mod_cast m
  rw [L, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem right_ge (k : ℕ) :
    (2:ℚ)^(up k) / 3^k ≤ R k := by
  have m : 2^(up k) * 1000000 ≤ rightNat k * (3:ℕ)^k :=
    (Nat.lt_mul_div_succ (2^(up k) * 1000000) (show 0 < (3:ℕ)^k by positivity)).le.trans_eq (Nat.mul_comm _ _)
  rw [R, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast m

end LongPath
