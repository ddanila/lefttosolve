import Mathlib

namespace A394500

/-- The constant accumulated by the dyadic primorial estimate. -/
def primorialPowerConstant : ℕ → ℕ
  | 0 => 1
  | d + 1 => 3 ^ (d + 1) * primorialPowerConstant d

private theorem primorialPowerConstant_pos (d : ℕ) : 0 < primorialPowerConstant d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [primorialPowerConstant]
    positivity

/-- Bertrand's postulate lets the primorial absorb one further power at each stage. -/
theorem primorial_power_bound (d n : ℕ) (hn : 2 ^ (d + 1) ≤ n) :
    n ^ d ≤ primorialPowerConstant d * primorial n := by
  induction d generalizing n with
  | zero => simpa [primorialPowerConstant] using Nat.succ_le_of_lt (primorial_pos n)
  | succ d ih =>
    let C := primorialPowerConstant d
    change n ^ (d + 1) ≤ (3 ^ (d + 1) * C) * primorial n
    let m := n / 2
    have hm : 2 ^ (d + 1) ≤ m := by
      rw [show d + 1 + 1 = (d + 1) + 1 by rfl, pow_succ] at hn
      dsimp [m]
      omega
    have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
    have hmn : m ≤ n := by dsimp [m]; omega
    obtain ⟨p, hp, hmp, hpt⟩ := Nat.exists_prime_lt_and_le_two_mul m hmpos.ne'
    have hpn : p ≤ n := by dsimp [m] at hpt; omega
    have hfactor : primorial m * p ∣ primorial n := by
      rw [← Nat.add_sub_of_le hmn, primorial_add]
      apply mul_dvd_mul_left
      apply Finset.dvd_prod_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩
    have hproduct : primorial m * m ≤ primorial n :=
      (Nat.mul_le_mul_left _ hmp.le).trans (Nat.le_of_dvd (primorial_pos _) hfactor)
    have hthree : n ≤ 3 * m := by dsimp [m] at *; omega
    calc
      n ^ (d + 1) ≤ (3 * m) ^ (d + 1) := Nat.pow_le_pow_left hthree _
      _ = 3 ^ (d + 1) * (m ^ d * m) := by rw [mul_pow, pow_succ m d]
      _ ≤ 3 ^ (d + 1) * (C * primorial m * m) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ih m hm))
      _ = (3 ^ (d + 1) * C) * (primorial m * m) := by ring
      _ ≤ (3 ^ (d + 1) * C) * primorial n := Nat.mul_le_mul_left _ hproduct

/-- From this base onwards a polynomial prime bound fits below the earlier primorial. -/
def polynomialCutoff (B k : ℕ) : ℕ :=
  let d := max k 2
  max (2 ^ (d + 2) + 1) ((B + 1) * (2 ^ (d + 1) * primorialPowerConstant (d + 1)))

theorem primorial_dominates (B k : ℕ) :
    ∀ q ≥ polynomialCutoff B k, B * q ^ k + q ^ 2 ≤ primorial (q - 1) := by
  let d := max k 2
  let C := primorialPowerConstant (d + 1)
  have hC : 0 < C := primorialPowerConstant_pos _
  let A := 2 ^ (d + 1) * C
  intro q hq
  have hq₀ : 2 ^ (d + 2) + 1 ≤ q := (le_max_left _ _).trans hq
  have hq₁ : (B + 1) * A ≤ q := (le_max_right _ _).trans hq
  have hbase : 0 < 2 ^ (d + 2) := by positivity
  have hqpos : 0 < q := by omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hpow : q ^ (d + 1) ≤ A * primorial (q - 1) := by
    calc
      q ^ (d + 1) ≤ (2 * (q - 1)) ^ (d + 1) := by
        apply Nat.pow_le_pow_left
        omega
      _ = 2 ^ (d + 1) * (q - 1) ^ (d + 1) := mul_pow ..
      _ ≤ A * primorial (q - 1) := by
        have hh := Nat.mul_le_mul_left (2 ^ (d + 1)) (primorial_power_bound (d + 1) (q - 1) (Nat.le_sub_of_add_le hq₀))
        simpa [A, C, Nat.mul_assoc] using hh
  apply Nat.le_of_mul_le_mul_left _ hA
  calc
    A * (B * q ^ k + q ^ 2) ≤ A * (B * q ^ d + q ^ d) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hqpos (le_max_left k 2)))
        (Nat.pow_le_pow_right hqpos (le_max_right k 2)))
    _ = ((B + 1) * A) * q ^ d := by ring
    _ ≤ q * q ^ d := Nat.mul_le_mul_right _ hq₁
    _ = q ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ A * primorial (q - 1) := hpow

#print axioms primorial_dominates

end A394500
